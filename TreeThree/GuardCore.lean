import TreeThree.AfterBand

/-! A guard is a nonempty chain of ones with a single zero at the end.
Several such branches are added at the last green vertex of a line.
Each branch has its own height, bounded by a common cap. -/
namespace TreeThree.Guard
open NativeBranches FundingShapes GoucherShape GoucherReflect Band
open NativeComb (Mono)

structure Tag where
  k : Nat
  height : Nat → Nat
  cap : Nat
  two : 2 ≤ k
  bound : ∀ i, height i ≤ cap

def Tag.fee (u : Tag) := u.k*(u.cap+2)

/-- A cut at i examines the last k−i source positions and the first
i+1 target positions. An injective matching at equal k connects them. -/
def Tag.Leq (u v : Tag) := u.k ≤ v.k ∧
  (u.k = v.k → ∀ i < u.k, ∀ a b,
    (∀ j, i ≤ j → j < u.k → a ≤ u.height j) →
    (∀ j, j ≤ i → v.height j ≤ b) → a ≤ b)

def arm (n : Nat) := stem C (n+1) (leaf B)

def extend {n : Nat} (u : Tag) (ks : Fin n → Bi) (i : Fin (n+u.k)) :=
  if h : i.val < n then ks ⟨i.val,h⟩ else
    arm (u.height (i.val-n))

def base (u : Tag) (j : Nat) (X : Mono) := graft C (extend u (kids 0 j X))

variable {u v : Tag} {j k n m a b : Nat} {S T : Bi} {X Y : Mono}

theorem refl (S : Bi) : Enters S S :=
  (NativeBranches.exact ..).mpr ⟨⟨id,fun h => h,fun _ => rfl,fun _ _ => rfl⟩⟩

theorem trans (s : Enters S T) {U : Bi} (t : Enters T U) : Enters S U := by
  obtain ⟨a⟩ := (NativeBranches.exact ..).mp s
  obtain ⟨b⟩ := (NativeBranches.exact ..).mp t
  exact (NativeBranches.exact ..).mpr ⟨b.comp a⟩

theorem armSize (n : Nat) : (arm n).nodes.length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : arm (n+1) = unary C (arm n) := rfl
    rw [eq,unary,GoucherSize.sizeGraft]
    simp [List.finRange,List.ofFn_succ,ih]
    omega

theorem armLe (h : Enters (arm n) (arm m)) : n ≤ m := by
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp h
  have le : (arm n).nodes.length ≤ (arm m).nodes.length :=
    NativeChildren.finiteInjection f.f (fun _ _ => f.inj)
  rw [armSize,armSize] at le
  omega

@[simp] theorem left (u : Tag) (ks : Fin n → Bi) (i : Fin n) :
    extend u ks (i.castAdd u.k) = ks i := by simp [extend]

@[simp] theorem right (u : Tag) (ks : Fin n → Bi) (i : Fin u.k) :
    extend u ks (Fin.natAdd n i) = arm (u.height i) := by simp [extend]

private theorem extendBound (u : Tag) (ks : Fin n → Bi) (r : Nat)
    (f : Fin (n+r) → Bi)
    (old : ∀ i : Fin n, f (i.castAdd r) = ks i)
    (extra : ∀ i, n ≤ i.val → (f i).nodes.length ≤ u.cap+2) :
    (graft C f).nodes.length ≤ (graft C ks).nodes.length + r*(u.cap+2) := by
  induction r with
  | zero =>
    have eq : f=ks := funext old
    rw [eq,Nat.zero_mul]; exact Nat.le_refl _
  | succ r ih =>
    let g (i : Fin (n+r)) := f i.castSucc
    have h := ih g (fun i => old i) (fun i le => extra _ le)
    have e := extra (Fin.last (n+r)) (by simp)
    rw [GoucherSize.sizeGraft] at h ⊢
    have range : List.finRange (n+(r+1)) = _ := @List.finRange_succ_last (n+r)
    rw [range,List.map_append,List.map_map,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.succ_mul]
    simp only [Function.comp_def,g] at h ⊢
    omega

theorem baseSize (u : Tag) (j : Nat) (X : Mono) :
    (base u j X).nodes.length ≤ (body 0 j X).nodes.length + u.fee := by
  apply extendBound u (kids 0 j X) u.k (extend u (kids 0 j X)) (left _ _)
  intro i le
  rw [extend,dif_neg (by omega),armSize]
  exact Nat.add_le_add_right (u.bound _) _

theorem noFork {c : Fin 2} {ks : Fin n → Bi} (le : 2 ≤ n) (m : Nat) :
    ¬Enters (graft c ks) (arm m) := by
  induction m with
  | zero =>
    intro h
    obtain ⟨_,hit⟩ := forcedDive c C ks (fun _ : Fin 1 => leaf B) le h
    exact noLeaf (by omega : 0<n) hit
  | succ m ih =>
    intro h
    obtain ⟨_,hit⟩ := forcedDive c C ks (fun _ : Fin 1 => arm m) le h
    exact ih hit

theorem noBlue {ks : Fin n → Bi} (le : 0 < n) (m : Nat) :
    ¬Enters (graft B ks) (arm m) := by
  induction m with
  | zero =>
    intro h
    rcases (constructorLaw B C ks (fun _ : Fin 1 => leaf B)).mp h with ⟨eq,_⟩|⟨_,hit⟩
    · contradiction
    exact noLeaf le hit
  | succ m ih =>
    intro h
    rcases (constructorLaw B C ks (fun _ : Fin 1 => arm m)).mp h with ⟨eq,_⟩|⟨_,hit⟩
    · contradiction
    exact ih hit

theorem armZero (n : Nat) : Enters (leaf B) (arm n) := by
  induction n with
  | zero => exact (constructorLaw ..).mpr (.inr ⟨0,refl _⟩)
  | succ n ih =>
    exact (constructorLaw B C Fin.elim0 (fun _ : Fin 1 => arm n)).mpr (.inr ⟨0,ih⟩)

theorem noArm (n : Nat) (i : Fin (0+j+1)) : ¬ Enters (arm n) (kids 0 j X i) := by
  rw [kids,if_neg (by omega)]
  split
  · exact noLeaf (by decide : 0 < 1)
  · intro h
    obtain ⟨e⟩ := trans (armZero n) h
    have eq : C = B := e.label (u:=[]) (leaf B).root
    contradiction

theorem noShort {ks : Fin n → Bi} (pos : 0 < n) : ¬ Enters (graft C ks) long := by
  intro h
  rcases (constructorLaw ..).mp h with ⟨eq,_⟩|⟨_,sub⟩
  · contradiction
  exact noLeaf pos sub

theorem armOnly (i : Fin (0+j+1+u.k)) (cmp : Enters (arm n) (extend u (kids 0 j X) i)) :
    ∃ a : Fin u.k, i = Fin.natAdd (0+j+1) a ∧ n ≤ u.height a := by
  cases i using Fin.addCases with
  | left i => rw [left] at cmp; exact (noArm n i cmp).elim
  | right i => rw [right] at cmp; exact ⟨i,rfl,armLe cmp⟩

theorem baseIn (u : Tag) (j : Nat) (X : Mono) : Enters (body 0 j X) (base u j X) := by
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,fun i => i.castAdd _,fun i j e => by have r := congrArg Fin.val e; exact Fin.ext r,?_⟩
  intro i
  rw [left]
  exact refl _

theorem lineNoArm (h : Line S) (n : Nat) : ¬Enters S (arm n) := by
  induction h with
  | bottom pos => exact noFork (by omega) n
  | step _ _ _ ih => exact fun cmp => ih (drop cmp)

theorem lineNoSlot (h : Line S) (i : Fin (0+j+1+u.k)) :
    ¬Enters S (extend u (kids 0 j X) i) := by
  cases i using Fin.addCases with
  | left i => rw [left]; exact h.noKid _
  | right i => rw [right]; exact lineNoArm h _

end TreeThree.Guard
