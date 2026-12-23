import TreeThree.ProfileTrees

/-! Exact staging of a controlled game. A finite part can be moved to
the front as soon as the profile test lets us schedule every type in it.
The other part can be infinite. Only the forward separation matters. -/
namespace TreeThree.Capacity
open TreeResearch GlobalExchange StandardTree Profile ProfileTrees
open scoped Classical

variable {q t u n m : Nat} {A B C : Tree q → Prop}

/-- Every type occurs exactly once, up to mutual embedding. -/
def Catalogue (A : Tree q → Prop) (xs : List (Tree q)) :=
  Permit A xs ∧ Unique E xs ∧ ∀ x, A x → Present E xs x

def Size (A : Tree q → Prop) (n : Nat) :=
  ∃ xs, Catalogue A xs ∧ xs.length = n

def Before (A B : Tree q → Prop) :=
  ∀ x, A x → ∀ y, B y → ¬ E x y

def Cheap (A : Tree q → Prop) (t : Nat) :=
  ∀ x, A x → x.n ≤ t

/-- An arbitrary bad sequence in a class has at most as many terms as
any catalogue covering that class, whatever its starting budget. -/
theorem count {xs ys : List (Tree q)} (unique : Unique E xs)
    (covered : ∀ x∈xs, Present E ys x) : xs.length ≤ ys.length := by
  let f (x : Tree q) := if h : Present E ys x then h.choose else x
  have same (x : Tree q) : E x (f x) ∧ E (f x) x := by
    unfold f
    split
    · exact (‹Present E ys x›.choose_spec).2
    · exact ⟨law.refl _,law.refl _⟩
  have nd : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ unique
    intro x y ne eq
    have a := same x
    rw [eq] at a
    exact ne ⟨law.trans a.1 (same y).2,law.trans (same y).1 a.2⟩
  rw [←List.length_map (f:=f)]
  apply NativeChildren.count nd
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  have h := covered x hx
  rw [show f x = h.choose by unfold f; rw [dif_pos h]]
  exact h.choose_spec.1

theorem Size.unique (a : Size A n) (b : Size A m) : n = m := by
  obtain ⟨xs,x,ex⟩ := a
  obtain ⟨ys,y,ey⟩ := b
  rw [←ex,←ey]
  exact Nat.le_antisymm (count x.2.1 (fun z hz => y.2.2 z (x.1 z hz)))
    (count y.2.1 (fun z hz => x.2.2 z (y.1 z hz)))

theorem Cheap.size (a : Cheap A t) : Size A (peak t A) := by
  obtain ⟨xs,l,p,len⟩ := (peakSpec t A).1
  have best := optimal l p len
  exact ⟨xs,⟨p,best.1.1,fun x hx => best.initial law hx (a x hx)⟩,len⟩

private theorem splitLength {α : Type} (f : α → Bool) (xs : List α) :
    (xs.filter fun x => !(f x)).length + (xs.filter f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [h] <;> omega

/-- With the finite side scheduled completely, a suffix is as powerful
as if all its moves started after the entire finite side. -/
theorem jump {xs : List (Tree q)} (all : Catalogue A xs)
    (ready : Fits E Tree.n t xs) (sep : Before A B) :
    peak t (fun x => A x ∨ B x) = xs.length + peak (t+xs.length) B := by
  apply Nat.le_antisymm
  · obtain ⟨zs,l,p,len⟩ := (peakSpec t (fun x => A x ∨ B x)).1
    let keep (x : Tree q) := decide (B x)
    let front := zs.filter (fun x => !(keep x))
    have cap : front.length ≤ xs.length := by
      apply count ((necessary l).1.filter _)
      intro x hx
      obtain ⟨h,no⟩ := List.mem_filter.mp hx
      exact all.2.2 x ((p x h).resolve_right (by simpa [keep] using no))
    have back := DecimalExchange.insidePlay E Tree.n keep l
    have lim := (peakSpec (t+xs.length) B).2 (zs.filter keep)
      (relax back (Nat.add_le_add_left cap t)) (fun x hx =>
        of_decide_eq_true (List.mem_filter.mp hx).2)
    rw [←len,←splitLength keep zs]
    exact Nat.add_le_add cap lim
  · obtain ⟨ys,perm,ok⟩ := sufficient law ready
    obtain ⟨zs,zgood,zok,len⟩ := (peakSpec (t+xs.length) B).1
    have ygood (x) (hx : x ∈ ys) := all.1 x (perm.mem_iff.mpr hx)
    have both := DecimalExchange.join ok (by
      rw [←perm.length_eq]
      exact zgood : TreeLegal (t+ys.length) zs)
      (fun x hx z hz => sep x (ygood x hx) z (zok z hz))
    have lim := (peakSpec t (fun x => A x ∨ B x)).2 _ both (fun x hx =>
      (List.mem_append.mp hx).imp (ygood x) (zok x))
    rwa [List.length_append,←perm.length_eq,len] at lim

theorem stage (sep : Before A B) (cheap : Cheap A t) :
    peak t (fun x => A x ∨ B x) = peak t A + peak (t + peak t A) B := by
  obtain ⟨xs,l,p,len⟩ := (peakSpec t A).1
  have best := optimal l p len
  have full : Catalogue A xs :=
    ⟨p,best.1.1,fun x hx => best.initial law hx (cheap x hx)⟩
  rw [jump full best.1 sep,len]

theorem stageSize (sep : Before A B) (cheap : Cheap A t) (size : Size A n) :
    peak t (fun x => A x ∨ B x) = n + peak (t+n) B := by
  rw [stage sep cheap,cheap.size.unique size]

/-- Subtract a downward-closed overlap using the same staging theorem.
The sets need only be separated inside the bounded class. -/
theorem difference (cheap : Cheap A t) (size : Size A n)
    (overlap : Size (fun x => A x ∧ B x) m)
    (closed : ∀ x y, A x → A y → B y → E x y → B x) :
    Size (fun x => A x ∧ ¬ B x) (n-m) := by
  let L := fun x => A x ∧ ¬ B x
  let H := fun x => A x ∧ B x
  have sep : Before L H := fun x hx y hy e => hx.2 (closed x y hx.1 hy.1 hy.2 e)
  have lc : Cheap L t := fun x hx => cheap x hx.1
  have hc : Cheap H (t+peak t L) :=
    fun x hx => Nat.le_trans (cheap x hx.1) (Nat.le_add_right ..)
  have eq : (fun x => L x ∨ H x) = A := by
    funext x
    apply propext
    exact ⟨fun h => h.elim And.left And.left,fun a =>
      if b : B x then Or.inr ⟨a,b⟩ else Or.inl ⟨a,b⟩⟩
  have h := stage sep lc
  rw [eq,cheap.size.unique size,hc.size.unique overlap] at h
  rw [show n-m = peak t L by omega]
  exact lc.size

/-- Two finite sectors followed by an arbitrary residual. The second
sector may be unaffordable before the first one has been spent. -/
theorem stages (ab : Before A B) (ac : Before A C) (bc : Before B C)
    (a : Cheap A t) (b : Cheap B (t+n)) (na : Size A n) (nb : Size B m) :
    peak t (fun x => A x ∨ B x ∨ C x) = (n+m) + peak (t+(n+m)) C := by
  have sep : Before A (fun x => B x ∨ C x) :=
    fun x hx y hy => hy.elim (ab x hx y) (ac x hx y)
  rw [stageSize sep a na,stageSize bc b nb,Nat.add_assoc t n m,Nat.add_assoc n m]

#print axioms jump
#print axioms stage
#print axioms stages
end TreeThree.Capacity
