import TreeThree.NinePackOrder

/-! The packed forest fits its allowance, misses the protected
single-arm marker, and retains any comparison from a low tree. -/
namespace TreeThree.Nine.Pack
open NativeBranches FundingShapes EJ
open Shift (Clean Payload)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter main)
open EightFour (pairSize pairStem)

variable {w M A X Y : Bi} {n : Nat} {xs : Fin n → Bi}

private theorem pairClean (a : Clean A) (b : Clean X) : Clean (pair A X) :=
  ⟨SevenCode.goodPair a.1 b.1,SevenCode.goodPair a.2 b.2⟩

private theorem green (h : ¬ Has Y) : Clean Y := Eight.Multi.greenClean h

theorem clean (h : Marker M) (f : Pack w M) : Clean f.code := by
  cases f with
  | plain xs clear _ =>
    have ok (i) : Clean (arms M xs i) := by
      cases i using Fin.cases with
      | zero => exact h.clean
      | succ j => exact green (clear j)
    exact ⟨T5.Good.node (fun i => (ok i).1),T5.Good.node (fun i => (ok i).2)⟩
  | side X Y _ c _ pure => exact pairClean (pairClean h.clean c) (green pure)
  | twin Y pure => exact pairClean (ShiftGood.unitClean (ShiftGood.unitClean h.clean)) (green pure)

private theorem headAvoid (f : Pack w M) :
    ¬ Enters (unary C (unary C (unary C M))) f.head := by
  intro e
  cases f with
  | plain =>
    exact noParent M (into (SevenArms.up _) (into (SevenArms.up _) e))
  | side _ _ _ _ no _ => exact noPairMark no (into (SevenArms.up _) e)
  | twin => exact noParent _ e

theorem avoid (h : Marker M) (f : Pack w M) : ¬ Enters (stem C 4 M) f.code := by
  rw [codeFrame]
  intro e
  obtain ⟨i,d⟩ := below e
  cases i using Fin.cases with
  | zero => exact f.headAvoid d
  | succ j =>
    exact f.pure j (into h.blue (into (SevenArms.up _)
      (into (SevenArms.up _) (into (SevenArms.up _) d))))

private theorem frameSize (X : Bi) (xs : Fin n → Bi) :
    (frame X xs).nodes.length =
      1 + (X.nodes.length + ((List.finRange n).map (fun i => (xs i).nodes.length)).sum) := by
  rw [frame,GoucherSize.sizeGraft]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,T5.main,T5.slot,Function.comp_def,List.sum_cons]

private theorem doubleSize (z X Y : Bi) :
    (frame z (arms X (fun _ : Fin 1 => Y))).nodes.length =
      1 + (z.nodes.length + (X.nodes.length + Y.nodes.length)) := by
  rw [frameSize]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,T5.main,T5.slot,Function.comp_def,List.sum_cons,
    List.ofFn_zero,List.sum_nil,Nat.add_zero]

theorem size (h : Marker M) (s : Payload w) (f : Pack w M) :
    f.code.nodes.length + 6 ≤ f.orig.nodes.length + 11 := by
  have bound := h.size
  cases f with
  | plain =>
    rw [orig,code,frameSize,frameSize,s.size]
    omega
  | side =>
    rw [orig,code,doubleSize,pairSize,pairSize,s.size]
    omega
  | twin =>
    rw [orig,code,doubleSize,pairSize,T5.unarySize,T5.unarySize,s.size]
    omega

private theorem notPure (b : Has A) (no : ¬ Has Y) : ¬ Enters (Mixed.low A) Y :=
  fun e => no (into b (into (MixedLow.insert A) e))

private theorem notPlain (h : Marker M) (b : Has A) (clear : ∀ i, ¬ Has (xs i)) :
    ¬ Enters (Mixed.low A) (frame M xs) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,a,inj,sub⟩|⟨i,d⟩
  · have forced (i) (blue : Has (arms M xs i)) : i = 0 := by
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact (clear j blue).elim
    have first := forced (a 0) (sub 0)
    have second := forced (a 1) (sub 1)
    exact (by decide : (0 : Fin 4) ≠ 1) (inj _ _ (first.trans second.symm))
  cases i using Fin.cases with
  | zero => exact h.notLow b d
  | succ j => exact notPure b (clear j) d

theorem reach (h : Marker M) (_s : Payload w) (f : Pack w M) (b : Has A)
    (e : Enters (Mixed.low A) f.code) : Enters A f.orig := by
  cases f with
  | plain xs clear _ => exact (notPlain h b clear e).elim
  | side X Y _ _ _ clear =>
    rcases Eight.divePair e with d|d
    · rcases Eight.divePair d with hit|hit
      · exact (h.notLow b hit).elim
      exact into (MixedLow.insert A) (into hit (rootChild
        (a:=arms (unary B w) (arms X (fun _ : Fin 1 => Y))) 1))
    exact (notPure b clear d).elim
  | twin Y clear =>
    rcases Eight.divePair e with d|d
    · obtain ⟨_,a⟩ := forcedDive _ _ _ _ (by decide : 1 < 4) d
      obtain ⟨_,b'⟩ := forcedDive _ _ _ _ (by decide : 1 < 4) a
      exact (h.notLow b b').elim
    exact (notPure b clear d).elim

#print axioms clean
#print axioms avoid
#print axioms size
#print axioms reach
end TreeThree.Nine.Pack
