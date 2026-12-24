import TreeThree.ShiftPhase

/-! The common unrestricted side game may be played with every
blue-containing move first, followed by an entire one-colour game. -/
namespace TreeThree.OpenFormula
open TreeResearch GlobalExchange
open DGoal (F L Safe Eligible)
open OpeningHC (D)
open Small (Bi hit E)
open MustPlay (remaining)
open T5Wide (Open)
open MultiOrder (Only)
open OpeningLift (anyTree)

def front := [D.1,D.2,F,L]

theorem ready : SixClass.Prefix.Ready front := by
  obtain ⟨a,b,first,second,bad⟩ := Pairs.valid OpeningOne.member
  obtain ⟨c,third,uf,vf⟩ := DFour.valid DGoal.memberF
  obtain ⟨d,fourth,ul,vl⟩ := DFour.valid DGoal.memberL
  have fl : ¬ E F L := by unfold E; rw [←Alphabet.fits_iff]; decide +kernel
  refine ⟨?_,?_,D.1,[D.2,F,L],rfl,?_⟩
  · refine ⟨a.le,?_,b.le,?_,c.le,?_,by omega,by simp,trivial⟩
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    · exact ⟨bad,uf,ul⟩
    · exact ⟨vf,vl⟩
    exact fl
  · simp only [StandardTree.Permit,front,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq]
    exact ⟨first,second,third,fourth⟩
  unfold Only
  decide +kernel

theorem marked : remaining hit front = Safe := by
  funext T
  simp only [remaining,front,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,Safe,Eligible,Opening.after]
  exact propext ⟨fun ⟨m,a,b,c,d⟩ => ⟨⟨⟨m,a,b⟩,c⟩,d⟩,fun ⟨⟨⟨m,a,b⟩,c⟩,d⟩ => ⟨m,a,b,c,d⟩⟩

theorem full : remaining anyTree front = Open := by
  funext T
  apply propext
  rw [Open,←marked]
  constructor
  · intro h
    by_cases m : Only 1 T
    · exact .inr m
    exact .inl ⟨m,h.2⟩
  rintro (h|h)
  · exact ⟨trivial,h.2⟩
  exact ⟨trivial,fun S m e => ready.marked S m (MultiOrder.ideal _ _ _ e h)⟩

theorem split {t : Nat} (big : 8 ≤ t) : peak t Open =
    peak t Safe + peak (t+peak t Safe) (fun _ : Tree 1 => True) := by
  have fund : 128 ≤ t + peak t (remaining hit front) := by
    rw [marked]
    have h := SafeBoost.baseSize.trans
      ((SafeGrowth.start SafeSeed.seed).trans (FundingTail.peakMono _ big))
    omega
  have cap := ShiftPhase.separate ready (.head _) fund
  rw [full,marked] at cap
  exact cap

#print axioms split
end TreeThree.OpenFormula
