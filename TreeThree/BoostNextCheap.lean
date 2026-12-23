import TreeThree.BoostNextScheme

/-! A single 011 tag suffices even when the source ranges over all
Safe trees. The extra exclusions in stage 1 serve subsequent levels. -/
namespace TreeThree.BoostNext
open NativeBranches (real)
open SafePair (data represent)
open SafeMark (forkLimited frameLimited right forkSize frameSize lift)
open FundingShapes
open DGoal (Safe)
open SafeGrowth (Low)
open GlobalExchange

private theorem cheapFee {X A : Small.Bi} (hx : Safe X) (ha : Low A) :
    (box 0 X A).n = X.n+A.n+5 := by
  change (fork C (SafeMark.frame (width 0) (data X)) (data A)).nodes.length = _
  rw [forkSize,frameSize,data,data,DModel.size hx.1.1,DModel.size ha.1.1.1]
  unfold width
  omega

private theorem cheapGood {X A : Small.Bi} (hx : Safe X) (ha : Low A) : Safe (box 0 X A) :=
  DModel.safe (EJ.into (represent ha.1).1 (right _ _))
    (forkLimited (frameLimited _ (represent hx).2) (represent ha.1).2)

private theorem cheapOrder {X Y A B : Small.Bi} (hx : Safe X) (hy : Safe Y)
    (ha : Low A) (hb : Low B) (e : Small.E (box 0 X A) (box 0 Y B)) :
    Small.E X Y ∧ (X=Y → Small.E A B) := by
  obtain ⟨l,r⟩ := nativeOrder (h:=0) (x:=data X) (y:=data Y) (a:=data A)
    (forbidden (h:=0) hb) ((NativeBranches.exact ..).mpr e)
  exact ⟨lift hx hy l,fun eq => lift ha.1 hb.1 (r (by rw [eq]))⟩

theorem cheap {t m n : Nat} (lo : 20 ≤ n) (seed : n ≤ peak 8 Low) (has : m ≤ peak t Safe) :
    SafeGrowth.jump n m ≤ peak (t+16) Safe := by
  by_cases pos : 0 < m
  · have s : Scheme Safe Low (box 0) 5 (fun x => 8+3*(x+1)) (SafeGrowth.pay n) := by
      refine ⟨cheapFee,cheapGood,cheapOrder,?_⟩
      intro x
      have h := SafeGrowth.paid lo seed x
      omega
    have result := s.step (SafeGrowth.upPay lo) pos has
    rw [show t+5+(8+3*(0+1))=t+16 by omega] at result
    exact result
  rw [show m=0 by omega]
  exact Nat.zero_le _

#print axioms cheap
end TreeThree.BoostNext
