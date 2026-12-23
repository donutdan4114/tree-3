import TreeThree.Mixed

/-! The three blue leaves keep an unmarked code out of any aligned
marked root. A dive can only add a comparison into a retained arm. -/
namespace TreeThree.MixedLow
open NativeBranches FundingShapes Mixed
open EJ (into Has rootChild)
open T5 (Setup Good)

variable {p q : Small.Bi} {a w y z A D : Bi}

theorem size (A : Bi) : (low A).nodes.length = A.nodes.length + 4 := by
  rw [low,DiagonalNext.frameSize,show (leaf B).nodes.length = 1 from rfl]

theorem insert (A : Bi) : Enters A (low A) := DiagonalNext.insert 3 _

theorem reflect (e : Enters (low A) (low D)) : Enters A D := DiagonalNext.cancel e

theorem avoid (s : Setup p q a (unary B w) y) (no : ¬ Enters (unary B w) A) :
    ¬ Enters (unary B w) (low A) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
  · contradiction
  rw [DiagonalNext.arms] at dive
  split at dive
  · exact no dive
  have h : (unary B w).nodes.length ≤ 1 := EChain.mono dive
  rw [s.size] at h
  omega

theorem good (s : Setup p q a (unary B w) y) (g : Good a A) :
    DGoal.Eligible p (real (low A)) := by
  refine T5Short.eligible s (DiagonalNext.frameTag (by decide : 0 < 3) A) ?_
  apply Good.node
  intro i
  rw [DiagonalNext.arms]
  split
  · exact g
  exact T5Short.leafGood s

private theorem dive {n : Nat} {u : Bi} {xs : Fin n → Bi}
    (clear : ∀ i, ¬ Has (xs i))
    (e : Enters (low A) (T5.frame z (T5.arms u xs))) :
    ∃ i, Enters (low A) (T5.arms z (T5.arms u xs) i) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|d
  · have first {i : Fin (n+1+1)} (h : Has (T5.arms z (T5.arms u xs) i)) : i.val < 2 := by
      cases i using Fin.cases with
      | zero => exact Nat.zero_lt_succ _
      | succ i =>
        cases i using Fin.cases with
        | zero => exact Nat.lt_succ_self _
        | succ j => exact (clear j h).elim
    have a := first (i:=f 0) (sub 0)
    have b := first (i:=f 1) (sub 1)
    have c := first (i:=f 2) (sub 2)
    have ab : (f 0).val ≠ (f 1).val := fun h =>
      (by decide : (0 : Fin 4) ≠ 1) (inj _ _ (Fin.ext h))
    have ac : (f 0).val ≠ (f 2).val := fun h =>
      (by decide : (0 : Fin 4) ≠ 2) (inj _ _ (Fin.ext h))
    have bc : (f 1).val ≠ (f 2).val := fun h =>
      (by decide : (1 : Fin 4) ≠ 2) (inj _ _ (Fin.ext h))
    omega
  exact d

private theorem large (A : Bi) : 4 ≤ (low A).nodes.length := by rw [size]; omega

private theorem clear : ¬ Has (leaf C) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,_⟩
  · contradiction
  exact Fin.elim0 i

theorem cross (_s : Setup p q a (unary B w) y) (x : Marked (unary B w))
    (e : Enters (low A) (code x)) : Enters A (old x) := by
  cases x with
  | root | stem | both => exact into (insert A) e
  | blue n =>
    obtain ⟨i,cmp⟩ := dive (z:=unary B w) (u:=leaf B) (xs:=fun _ : Fin n => leaf C)
      (fun _ => clear) e
    cases i using Fin.cases with
    | zero => exact into (insert A) (into cmp (rootChild (a:=T5.arms (unary B w) (blues n)) 0))
    | succ i =>
      have le : (low A).nodes.length ≤ 1 := by
        cases i using Fin.cases with
        | zero => exact EChain.mono cmp
        | succ j => exact EChain.mono cmp
      have := large A
      omega
  | green xs pure =>
    obtain ⟨i,cmp⟩ := dive (z:=unary B w) (u:=tip) pure e
    cases i using Fin.cases with
    | zero => exact into (insert A) (into cmp (rootChild (a:=T5.arms (unary B w) xs) 0))
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        have le : (low A).nodes.length ≤ 2 := EChain.mono cmp
        have := large A
        omega
      | succ j => exact into (insert A) (into cmp (rootChild (a:=T5.arms (unary B w) xs) j.succ))

#print axioms avoid
#print axioms reflect
#print axioms cross
#print axioms size
#print axioms good
end TreeThree.MixedLow
