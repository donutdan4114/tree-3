import TreeThree.Insertion
import MarkedPruning
import NativeChildren

/-! An optimal family is a relative ideal. Under order convexity of the
allowed class, the scheduling test involves just one rank at a time. -/
namespace TreeThree.ProfileTrees
open TreeResearch GlobalExchange Profile StandardTree
open scoped Classical
variable {q t k : Nat} {A : Tree q → Prop} {xs : List (Tree q)} {x y : Tree q}

abbrev E (x y : Tree q) := Nonempty (Embedding x y)

theorem law : Law (@E q) where
  refl x := ⟨⟨id,fun h => h,fun _ => rfl,fun _ _ => rfl⟩⟩
  trans := by rintro _ _ _ ⟨f⟩ ⟨g⟩; exact ⟨g.comp f⟩

theorem mono (e : E x y) : x.n ≤ y.n := by
  obtain ⟨f⟩ := e
  exact NativeChildren.finiteInjection f.f (fun _ _ => f.inj)

theorem cap (h : Fits E Tree.n t xs) (a : Permit A xs) : xs.length ≤ peak t A := by
  obtain ⟨ys,p,l⟩ := sufficient law h
  rw [p.length_eq]
  exact (peakSpec t A).2 _ l (fun z hz => a _ (p.mem_iff.mpr hz))

theorem optimal (l : TreeLegal t xs) (a : Permit A xs) (len : xs.length = peak t A) :
    Maxed E Tree.n A t xs := by
  refine ⟨necessary l,a,?_⟩
  intro x ax h
  have lim := cap (A:=A) h (by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|mem
    · exact ax
    · exact a z mem)
  rw [List.length_cons,len] at lim
  omega

def Convex (A : Tree q → Prop) :=
  ∀ {x y z}, A x → E x y → E y z → A z → A y

def Ideal (A : Tree q → Prop) (xs : List (Tree q)) :=
  ∀ {x z}, A x → z∈xs → E x z → Present E xs x

theorem ideal (m : Maxed E Tree.n A t xs) : Ideal A xs :=
  fun a h e => m.downward law mono a h e

def Shadow (xs : List (Tree q)) (k : Nat) (x : Tree q) :=
  ∃ z∈xs, z.n=k+1 ∧ E x z

noncomputable def below (xs : List (Tree q)) (k : Nat) :=
  xs.countP (fun x => decide (x.n ≤ k))

noncomputable def covered (xs : List (Tree q)) (k : Nat) :=
  xs.countP (fun x => decide (x.n ≤ k ∧ Shadow xs k x))

theorem shadow (c : Convex A) (a : Permit A xs) (d : Ideal A xs) (hx : x∈xs) :
    Ready E Tree.n xs k x ↔ x.n ≤ k ∧ ¬Shadow xs k x := by
  constructor
  · intro r
    refine ⟨r x hx (law.refl _),?_⟩
    rintro ⟨z,hz,sz,e⟩
    have := r z hz e
    omega
  · rintro ⟨small,none⟩ y hy ⟨f⟩
    apply Nat.le_of_not_gt
    intro big
    obtain ⟨u,s,g,h,_⟩ := MarkedPruning.interpolate f
      (show x.n ≤ k+1 by omega) big
    obtain ⟨z,hz,e,b⟩ := d (c (a _ hx) ⟨g⟩ ⟨h⟩ (a _ hy)) hy ⟨h⟩
    have := mono e
    have := mono b
    exact none ⟨z,hz,by omega,law.trans ⟨g⟩ e⟩

private theorem partition {α : Type} (xs : List α) (p r : α → Prop) [DecidablePred p] [DecidablePred r] :
    xs.countP (fun x => decide (p x ∧ ¬r x)) +
    xs.countP (fun x => decide (p x ∧ r x)) =
    xs.countP (fun x => decide (p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hp : p x <;> by_cases hr : r x <;>
      simp only [List.countP_cons,hp,hr,decide_true,decide_false,not_true_eq_false,
        not_false_eq_true,true_and,false_and,if_true,if_false,Bool.false_eq_true] <;> omega

theorem identity (c : Convex A) (a : Permit A xs) (d : Ideal A xs) (k : Nat) :
    number E Tree.n xs k + covered xs k = below xs k := by
  have eq : number E Tree.n xs k =
      xs.countP (fun x => decide (x.n ≤ k ∧ ¬Shadow xs k x)) := by
    apply List.countP_congr
    intro x hx
    simp only [decide_eq_true_eq,shadow c a d hx]
  rw [eq]
  exact partition xs (fun x => x.n ≤ k) (Shadow xs k)

/-- A test using only the selected classes of each rank and the shadow
of the next rank, with no choice of a play order. -/
def Test (A : Tree q → Prop) (t : Nat) (xs : List (Tree q)) :=
  Permit A xs ∧ Ideal A xs ∧ Unique E xs ∧
  ∀ j < xs.length, j + covered xs (t+j) < below xs (t+j)

theorem test (c : Convex A) (a : Permit A xs) (d : Ideal A xs) :
    Test A t xs ↔ ∃ ys, xs.Perm ys ∧ TreeLegal t ys := by
  change _ ↔ ∃ ys, xs.Perm ys ∧ Legal E Tree.n t ys
  rw [←schedule law]
  constructor
  · rintro ⟨_,_,u,h⟩
    refine ⟨u,fun j hj => ?_⟩
    have := h j hj
    have := identity c a d (t+j)
    omega
  · rintro ⟨u,h⟩
    refine ⟨a,d,u,fun j hj => ?_⟩
    have := h j hj
    have := identity c a d (t+j)
    omega

theorem reduction (c : Convex A) (t : Nat) :
    (∃ xs, Test A t xs ∧ xs.length=peak t A) ∧
    ∀ xs, Test A t xs → xs.length≤peak t A := by
  constructor
  · obtain ⟨xs,l,a,len⟩ := (peakSpec t A).1
    exact ⟨xs,(test c a (ideal (optimal l a len))).mpr ⟨xs,.refl _,l⟩,len⟩
  · intro xs h
    exact cap ((schedule law).mpr ((test c h.1 h.2.1).mp h)) h.1

#print axioms identity
#print axioms reduction
end TreeThree.ProfileTrees
