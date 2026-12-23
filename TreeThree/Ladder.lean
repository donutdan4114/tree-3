import TreeThree.DBin
import TreeThree.T5Short

/-! One layer of a recursive code. The marker v is arbitrary. Blue roots
are allotted w+3 marker branches. Green roots get w+2, one of which
must contain the marker with a green parent. -/
namespace TreeThree.Ladder
open NativeBranches FundingShapes
open scoped Classical

/-- The selected width is fixed across all layers of one encoding. -/
class Width where
  base : Nat
def width [w : Width] := w.base
variable [Width]

def goal (c : Fin 2) := if c = B then width+3 else width+2
variable (v : Bi)
def Active (x : Bi) := Enters v x
def pad (c : Fin 2) := if c = B then v else unary C v
def Hard (x : Bi) := ∀ c, ¬ Enters x (pad v c)

noncomputable def count {n : Nat} (xs : Fin n → Bi) :=
  Fintype.card {i // Active v (xs i)}
noncomputable def extra {n : Nat} (c : Fin 2) (xs : Fin n → Bi) :=
  max 1 (goal c - count v xs)
noncomputable def slots {n : Nat} (c : Fin 2) (xs : Fin n → Bi) :=
  EJ.join xs (fun _ : Fin (extra v c xs) => pad v c)
noncomputable def shell {n : Nat} (c : Fin 2) (xs : Fin n → Bi) :=
  graft C (slots v c xs)

omit [Width] in
theorem padGreen : pad v C = unary C v := rfl
omit [Width] in
theorem padBlue : pad v B = v := rfl
omit [Width] in
theorem usize : (unary C v).nodes.length = v.nodes.length+1 := by
  rw [unary,GoucherSize.sizeGraft]
  simp [List.finRange,List.ofFn_succ,Nat.add_comm]

omit [Width] in
theorem activeLevel (c : Fin 2) : Active v (pad v c) := by
  unfold pad
  split
  · exact EChain.self _
  exact EJ.rootChild (a:=fun _ : Fin 1 => v) 0

theorem activeShell {n : Nat} (c : Fin 2) (xs : Fin n → Bi) : Active v (shell v c xs) := by
  have h := EJ.rootChild (a:=slots v c xs)
    (Fin.natAdd n (⟨0,by unfold extra; omega⟩ : Fin (extra v c xs)))
  rw [slots,EJ.join_right] at h
  exact EJ.into (activeLevel v c) h

theorem arity {n : Nat} (c : Fin 2) (xs : Fin n → Bi) : 1 < n + extra v c xs := by
  have h : count v xs ≤ n :=
    (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le
  unfold extra goal
  split <;> omega

def mass {n : Nat} (xs : Fin n → Bi) :=
  ((List.finRange n).map fun i => (xs i).nodes.length).sum

theorem size {n : Nat} (c : Fin 2) (xs : Fin n → Bi) :
    (shell v c xs).nodes.length = 1 + (mass xs + extra v c xs * (pad v c).nodes.length) := by
  rw [shell,GoucherSize.sizeGraft]
  simp only [slots,mass,List.finRange,List.map_ofFn,List.ofFn_add,List.map_append,
    List.sum_append,Function.comp_def,EJ.join_left,EJ.join_right]
  simp

theorem hardShell {n : Nat} (c : Fin 2) (xs : Fin n → Bi) : Hard v (shell v c xs) := by
  have big : ¬ Enters (shell v c xs) v := by
    intro e
    have le := EChain.mono e
    rw [size] at le
    have lb := EChain.mono (activeLevel v c)
    have a := Nat.mul_le_mul_right (pad v c).nodes.length
      (show 1 ≤ extra v c xs by unfold extra; omega)
    rw [Nat.one_mul] at a
    omega
  intro d h
  unfold pad at h
  split at h
  · exact big h
  obtain ⟨_,dive⟩ := forcedDive _ _ _ _ (arity v c xs) h
  exact big dive

private theorem slotCount {n : Nat} (c : Fin 2) (xs : Fin n → Bi) :
    count v (slots v c xs) = count v xs + extra v c xs := by
  let A := {i // Active v (xs i)}
  let R := {i // Active v (slots v c xs i)}
  let left (i : A) : R := ⟨i.val.castAdd (extra v c xs),by
    rw [slots,EJ.join_left]; exact i.property⟩
  let right (j : Fin (extra v c xs)) : R := ⟨Fin.natAdd n j,by
    rw [slots,EJ.join_right]; exact activeLevel v _⟩
  let f : A ⊕ Fin (extra v c xs) → R := Sum.elim left right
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

theorem saturated {n : Nat} (c : Fin 2) {xs : Fin n → Bi} (h : count v xs ≤ width+1) :
    count v (slots v c xs) = goal c := by
  rw [slotCount v]
  unfold extra goal
  split <;> omega

omit [Width] in
theorem monotone {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}
    (f : Fin n → Fin m) (inj : Function.Injective f)
    (act : ∀ i, Active v (xs i) → Active v (ys (f i))) :
    count v xs ≤ count v ys ∧ (count v xs = count v ys → ∀ i, Active v (ys (f i)) → Active v (xs i)) := by
  let g : {i // Active v (xs i)} → {j // Active v (ys j)} :=
    fun i => ⟨f i.val,act _ i.property⟩
  have gi : Function.Injective g :=
    fun _ _ eq => Subtype.ext (inj (congrArg Subtype.val eq))
  refine ⟨Fintype.card_le_of_injective g gi,fun eq i h => ?_⟩
  obtain ⟨a,b⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨gi,eq⟩).2 ⟨f i,h⟩
  have e : a.val = i := inj (congrArg Subtype.val b)
  exact e ▸ a.property

structure Valid {n : Nat} (c : Fin 2) (xs : Fin n → Bi) : Prop where
  few : count v xs ≤ width+1
  pure : c = B → ∀ i, ¬ Active v (xs i)
  hard : ∀ i, Active v (xs i) → Hard v (xs i)

theorem shellCases {m n : Nat} {xs : Fin m → Bi} {ys : Fin n → Bi}
    {c d : Fin 2} (a : Valid v c xs) (b : Valid v d ys) (cmp : Enters (shell v c xs) (shell v d ys)) :
    (c = d ∧ ∃ f : Fin m → Fin n, Function.Injective f ∧
      ∀ i, Enters (xs i) (ys (f i)) ∧ (Active v (ys (f i)) → Active v (xs i))) ∨
    ∃ j, Active v (ys j) ∧ Enters (shell v c xs) (ys j) := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hits⟩|⟨j,e⟩
  · obtain ⟨le,back⟩ := monotone v (xs:=slots v c xs) (ys:=slots v d ys) f
      (fun _ _ => inj _ _) (fun i h => EJ.into h (hits i))
    have eq : c = d := by
      rw [saturated v c a.few,saturated v d b.few] at le
      rcases OpeningMark.bit c with h|h <;> rcases OpeningMark.bit d with k|k <;>
        rw [h,k] at le ⊢
      · exact (by change ¬ width+3 ≤ width+2; omega : ¬ goal B ≤ goal C) le |>.elim
      · let i : Fin (extra v c xs) := ⟨0,by unfold extra; omega⟩
        have z := hits (Fin.natAdd m i)
        rw [slots,EJ.join_right] at z
        generalize f (Fin.natAdd m i) = u at z
        cases u using Fin.addCases with
        | left j =>
          rw [slots,EJ.join_left] at z
          exact (b.pure k j (EJ.into (activeLevel v c) z)).elim
        | right j =>
          rw [slots,EJ.join_right,h,k] at z
          have sz := EChain.mono z
          change (unary C v).nodes.length ≤ v.nodes.length at sz
          rw [usize] at sz
          omega
    have same : count v (slots v c xs) = count v (slots v d ys) := by
      rw [saturated v c a.few,saturated v d b.few,eq]
    have branch (i : Fin m) :
        ∃ j : Fin n, f (i.castAdd _) = j.castAdd _ ∧ Enters (xs i) (ys j) ∧
          (Active v (ys j) → Active v (xs i)) := by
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
        exact (a.hard i (ret (activeLevel v d)) _ hit).elim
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
    exact .inr ⟨j,EJ.into (activeShell v c xs) e,e⟩
  | right j =>
    simp only [slots,EJ.join_right] at e
    exact (hardShell v c xs _ e).elim

end TreeThree.Ladder
