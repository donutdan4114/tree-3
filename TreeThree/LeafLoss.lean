import TreeThree.LeafReplay
import TreeThree.MixedFront
import TreeThree.GreensOrder
import TreeThree.GreensLow
import TreeThree.GreensShape

/-! Both seventh moves with a green leaf on the side are strictly
suboptimal. The gains hold in each fourth-move colour problem. -/
namespace TreeThree.LeafLoss
open NativeBranches FundingShapes
open EJ (into rootChild)
open Small (E hit)
open T5 (Setup Good frame arms)
open Mixed (Marked code old)
open LeafReplay (Rules)
open SevenClocks (value triple)

variable {p q Y : Small.Bi} {a w y z : Bi}

theorem mark (z : Bi) (x : Marked z) : Enters z (code x) := by
  cases x with
  | root => exact EChain.self _
  | stem | blue | green | both => exact MixedOrder.main _

theorem fee (sz : z.nodes.length = 4) (x : Marked z) :
    (code x).nodes.length ≤ (old x).nodes.length+4 := by
  cases x with
  | root | stem | both => exact Nat.le_add_right _ _
  | blue n =>
    rw [code,old,T5.frameSize sz,T5.frameSize sz]
    simp only [List.finRange,List.map_ofFn,Function.comp_def,MixedOrder.stripeSize,
      Mixed.blues,List.ofFn_const,List.sum_replicate_nat]
    have h : (leaf B).nodes.length = 1 := rfl
    rw [h]
    omega
  | green xs clear =>
    rw [code,old,T5.frameSize sz,T5.frameSize sz]
    have h : Mixed.tip.nodes.length = 2 := rfl
    simp only [Mixed.pad,List.finRange,List.map_ofFn]
    simp only [List.ofFn_succ,Function.comp_def,
      T5.main,T5.slot,h,List.sum_cons]
    omega

theorem eligible (s : Setup p q a z y) (x : Marked z)
    (g : Good a (old x)) : DGoal.Eligible p (real (code x)) := by
  apply T5Short.eligible s (into s.blue (mark _ x))
  cases x with
  | root | stem | both => exact g
  | blue n =>
    apply Good.node
    intro i
    cases i using Fin.cases with
    | zero => exact s.tag
    | succ j =>
      cases j using Fin.cases with
      | zero => exact T5Short.leafGood s
      | succ t => exact Good.tiny s (.stem 0 (by decide))
  | green xs clear =>
    apply Good.node
    intro i
    cases i using Fin.cases with
    | zero => exact s.tag
    | succ j =>
      cases j using Fin.cases with
      | zero => exact Good.tiny s (.stem 1 (by decide))
      | succ t =>
        have sub : Enters (xs t) (frame z xs) := rootChild (a:=arms z xs) t.succ
        exact ⟨fun e => g.1 (into e sub),fun e => g.2.1 (into e sub),fun e => g.2.2 (into e sub)⟩

theorem mixed (s : Setup p q a (unary B w) y) (step : Fifth.Follow p (real (unary B y)))
    (rev : E p (real (unary B a))) :
    Rules p q a (unary B w) y B C 1 4 (MixedFront.front (unary B w) y)
      (old (z:=unary B w)) code Mixed.low where
  setup := s
  step := step
  rev := rev
  room := by rw [MixedFront.length]; decide
  play := MixedFront.play s
  prefixOK := MixedFront.casesFront s
  prefixSep := MixedFront.separate s
  classify := by
    intro x hp hy high ban has
    exact (MixedShape.classify s (Fifth.ok step).1 hp hy high ban has).imp_left (fun h => ⟨by decide,h⟩)
  fee := fee s.size
  mark := mark _
  good := eligible s
  reflect := MixedOrder.reflect s
  price := fun A => (MixedLow.size A).le
  avoid := MixedLow.avoid s
  eligible := MixedLow.good s
  cancel := MixedLow.reflect
  cross := fun u _ e => MixedLow.cross s u e

theorem greens (s : Setup p q a (unary B w) y) (step : Fifth.Follow p (real (unary B y)))
    (rev : E p (real (unary B a))) :
    Rules p q a (unary B w) y C C 0 2 (GreensFront.front (unary B w) y)
      (Greens.old (z:=unary B w)) Greens.code Greens.low where
  setup := s
  step := step
  rev := rev
  room := by rw [GreensFront.length]
  play := GreensFront.play s
  prefixOK := GreensFront.casesFront s
  prefixSep := GreensFront.separate s
  classify := fun hp hy high ban has => .inr (GreensShape.classify s (Fifth.ok step).1 hp hy high ban has)
  fee := GreensLow.fee s
  mark := GreensLow.mark _
  good := GreensLow.eligible s
  reflect := GreensOrder.reflect s
  price := fun A => (GreensLow.size A).le
  avoid := GreensLow.avoid s
  eligible := GreensLow.good s
  cancel := GreensLow.reflect
  cross := GreensLow.cross s

def Gaps (p Y : Small.Bi) (z : Bi) :=
  5 + value hit p Y z 0 1 ≤ triple hit p Y z ∧
  2 + value hit p Y z 1 1 ≤ triple hit p Y z

theorem losses (s : Setup p q a (unary B w) y)
    (r : SixClass.Row p (real (unary B y)) (unary B w)) (rev : E p (real (unary B a))) :
    Gaps p (real (unary B y)) (unary B w) := by
  have m := LeafReplay.bound (mixed s r.follow rev)
  have g := LeafReplay.bound (greens s r.follow rev)
  rw [MixedFront.length,Fifth.exactResidual r.follow,SixClass.residual r,SevenClocks.split r] at m
  rw [GreensFront.length,Fifth.exactResidual r.follow,SixClass.residual r,SevenClocks.split r] at g
  unfold Gaps
  simp only [B,C] at m g ⊢
  omega

theorem both (h : SixClass.Row p Y z) : Gaps p Y z := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · apply losses T5.chain SixClass.chains
    rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
  apply losses T5.stars SixClass.stars
  rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)

#print axioms mixed
#print axioms greens
#print axioms losses
#print axioms both
end TreeThree.LeafLoss
