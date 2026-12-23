import TreeThree.DGoal
import TreeThree.EJCode

/-!
Only child subtrees containing the chain 01 need recursive coding.
The other children pass through unchanged. Saturate each green vertex to
three active children using copies of 011. Replace each blue vertex with
a green vertex having four active children, all copies of 01, and retain
its original payload as an inactive child when present.
-/
namespace TreeThree.DBin
open NativeBranches FundingShapes
open EJPrelude (M)
open scoped Classical

def Active (x : Bi) := Enters (M 0) x
def Hard (x : Bi) := ∀ k, ¬ Enters x (M k)

noncomputable def count {n : Nat} (xs : Fin n → Bi) :=
  Fintype.card {i // Active (xs i)}

def goal (c : Fin 2) := if c = B then 4 else 3
def level (c : Fin 2) := if c = B then 0 else 1
noncomputable def extra {n : Nat} (c : Fin 2) (xs : Fin n → Bi) :=
  max 1 (goal c - count xs)
noncomputable def slots {n : Nat} (c : Fin 2) (xs : Fin n → Bi) :=
  EJ.join xs (fun _ : Fin (extra c xs) => M (level c))
noncomputable def shell {n : Nat} (c : Fin 2) (xs : Fin n → Bi) :=
  graft C (slots c xs)

theorem arm {n : Nat} {a : Fin n → Bi} (c : Fin 2) (i : Fin n) :
    Enters (a i) (graft c a) := by
  apply (NativeBranches.exact ..).mpr
  apply BinaryNative.whole.mp
  exact (StandardTree.nativeMatchOrDive ..).mpr
    (.inr ⟨NativeGraft.child c a i,(NativeGraft.childMaps c a i).1⟩)

theorem has {x : Bi} (a : Active x) : EJ.Has x :=
  EJ.into (EJ.hasRoot _) a

theorem green {x : Bi} (a : Active x) : Enters (leaf C) x :=
  EJ.into (arm (a:=fun _ : Fin 1 => leaf C) B 0) a

theorem activeLevel (c : Fin 2) : Active (M (level c)) := by
  unfold level
  split
  · exact EChain.self _
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,id,fun _ _ h => h,fun _ => ?_⟩
  exact EJ.rootChild (a:=fun _ : Fin 1 => leaf C) 0

theorem dummy {n : Nat} (c : Fin 2) (xs : Fin n → Bi) :
    Enters (M (level c)) (shell c xs) := by
  have h := EJ.rootChild (a:=slots c xs)
    (Fin.natAdd n (⟨0,by unfold extra; omega⟩ : Fin (extra c xs)))
  rw [slots,EJ.join_right] at h
  exact h

theorem activeShell {n : Nat} (c : Fin 2) (xs : Fin n → Bi) : Active (shell c xs) :=
  EJ.into (activeLevel c) (dummy c xs)

theorem arity {n : Nat} (c : Fin 2) (xs : Fin n → Bi) : 1 < n + extra c xs := by
  have h : count xs ≤ n := by
    unfold count
    exact (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le
  unfold extra goal
  split <;> omega

theorem hardShell {n : Nat} (c : Fin 2) (xs : Fin n → Bi) : Hard (shell c xs) :=
  EJPrelude.noMarker (arity c xs)

private theorem slotCount {n : Nat} (c : Fin 2) (xs : Fin n → Bi) :
    count (slots c xs) = count xs + extra c xs := by
  let A := {i // Active (xs i)}
  let R := {i // Active (slots c xs i)}
  let left (i : A) : R := ⟨i.val.castAdd (extra c xs),by
    rw [slots,EJ.join_left]; exact i.property⟩
  let right (j : Fin (extra c xs)) : R := ⟨Fin.natAdd n j,by
    rw [slots,EJ.join_right]; exact activeLevel _⟩
  let f : A ⊕ Fin (extra c xs) → R := Sum.elim left right
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) h
    · have v : i.val.val = j.val.val := congrArg (fun a : R => a.val.val) h
      exact congrArg Sum.inl (Subtype.ext (Fin.ext v))
    · have v : i.val.val = n + j.val := congrArg (fun a : R => a.val.val) h
      omega
    · have v : n + i.val = j.val.val := congrArg (fun a : R => a.val.val) h
      omega
    have v : n + i.val = n + j.val := congrArg (fun a : R => a.val.val) h
    exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel v))
  have onto : Function.Surjective f := by
    rintro ⟨i,h⟩
    cases i using Fin.addCases with
    | left i =>
      rw [slots,EJ.join_left] at h
      exact ⟨.inl ⟨i,h⟩,rfl⟩
    | right i => exact ⟨.inr i,rfl⟩
  have eq := (Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm
  rw [Fintype.card_sum,Fintype.card_fin] at eq
  exact eq

theorem saturated {n : Nat} (c : Fin 2) {xs : Fin n → Bi} (h : count xs ≤ 2) :
    count (slots c xs) = goal c := by
  rw [slotCount]
  unfold extra goal
  split <;> omega

theorem monotone {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}
    (f : Fin n → Fin m) (inj : Function.Injective f)
    (act : ∀ i, Active (xs i) → Active (ys (f i))) :
    count xs ≤ count ys ∧ (count xs = count ys → ∀ i, Active (ys (f i)) → Active (xs i)) := by
  let g : {i // Active (xs i)} → {j // Active (ys j)} :=
    fun i => ⟨f i.val,act _ i.property⟩
  have gi : Function.Injective g :=
    fun _ _ eq => Subtype.ext (inj (congrArg Subtype.val eq))
  refine ⟨Fintype.card_le_of_injective g gi,fun eq i h => ?_⟩
  obtain ⟨a,b⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨gi,eq⟩).2 ⟨f i,h⟩
  have e : a.val = i := inj (congrArg Subtype.val b)
  exact e ▸ a.property

theorem smallDummy {n : Nat} (xs : Fin n → Bi) (no : ∀ i, ¬ Active (xs i)) :
    ¬ Enters (M 1) (shell B xs) := by
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,dive⟩
  · contradiction
  cases i using Fin.addCases with
  | left i =>
    rw [slots,EJ.join_left] at dive
    exact no i (EJ.into (activeLevel C) dive)
  | right i =>
    rw [slots,EJ.join_right] at dive
    exact Nat.not_succ_le_zero _ (EJPrelude.markerOrder dive)

structure Valid {n : Nat} (c : Fin 2) (xs : Fin n → Bi) : Prop where
  few : count xs ≤ 2
  pure : c = B → ∀ i, ¬ Active (xs i)
  hard : ∀ i, Active (xs i) → Hard (xs i)

theorem shellCases {m n : Nat} {xs : Fin m → Bi} {ys : Fin n → Bi}
    {c d : Fin 2} (a : Valid c xs) (b : Valid d ys) (cmp : Enters (shell c xs) (shell d ys)) :
    (c = d ∧ ∃ f : Fin m → Fin n, Function.Injective f ∧
      ∀ i, Enters (xs i) (ys (f i)) ∧ (Active (ys (f i)) → Active (xs i))) ∨
    ∃ j, Active (ys j) ∧ Enters (shell c xs) (ys j) := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hits⟩|⟨j,e⟩
  · obtain ⟨le,back⟩ := monotone (xs:=slots c xs) (ys:=slots d ys) f
      (fun _ _ => inj _ _) (fun i h => EJ.into h (hits i))
    have eq : c = d := by
      rw [saturated c a.few,saturated d b.few] at le
      rcases OpeningMark.bit c with h|h <;> rcases OpeningMark.bit d with k|k <;>
        rw [h,k] at le ⊢
      · exact (by decide : ¬ goal B ≤ goal C) le |>.elim
      · rw [h,k] at cmp
        exact (smallDummy ys (b.pure k) (EJ.into (dummy C xs) cmp)).elim
    have same : count (slots c xs) = count (slots d ys) := by
      rw [saturated c a.few,saturated d b.few,eq]
    have branch (i : Fin m) :
        ∃ j : Fin n, f (i.castAdd _) = j.castAdd _ ∧ Enters (xs i) (ys j) ∧
          (Active (ys j) → Active (xs i)) := by
      have hit := hits (i.castAdd _)
      have ret := back same (i.castAdd _)
      simp only [slots,EJ.join_left] at hit ret
      generalize f (i.castAdd _) = u at hit ret
      cases u using Fin.addCases with
      | left j =>
        rw [EJ.join_left] at hit ret
        exact ⟨j,rfl,hit,ret⟩
      | right j =>
        rw [EJ.join_right] at hit ret
        exact (a.hard i (ret (activeLevel d)) _ hit).elim
    let g (i : Fin m) := (branch i).choose
    have rule (i : Fin m) : f (i.castAdd _) = (g i).castAdd _ := (branch i).choose_spec.1
    refine .inl ⟨eq,g,?_,fun i => (branch i).choose_spec.2⟩
    intro i j h
    have z := rule i
    rw [h,←rule] at z
    exact Fin.castAdd_injective _ _ (inj _ _ z)
  cases j using Fin.addCases with
  | left j =>
    simp only [slots,EJ.join_left] at e
    exact .inr ⟨j,EJ.into (activeShell c xs) e,e⟩
  | right j =>
    simp only [slots,EJ.join_right] at e
    exact (hardShell c xs _ e).elim

end TreeThree.DBin
