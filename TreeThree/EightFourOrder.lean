import TreeThree.EightFourShape
import TreeThree.EightMultiOrder

/-! A comparison of the replays implies a comparison of the
original trees. Width separates the multi-arm forms from single
arms, and the protected single arm contains a forbidden marker. -/
namespace TreeThree.EightFour
open NativeBranches FundingShapes
open EJ (Has into hasRoot rootChild)
open Shift (Clean Payload)
open Eight (Multi)
open T5 (frame arms pair)
open Mixed (low)
open EightCover (Candidate)

variable {w A X Y H : Bi} {u : Candidate}

private theorem pairCmp (s : Payload w) (c : Clean Y)
    (e : Enters (pair (unary B w) X) (pair (unary B w) Y)) : Enters X Y := by
  obtain ⟨f,_,sub⟩ := MixedOrder.frameMatch (xs:=fun _ : Fin 1 => X) (ys:=fun _ : Fin 1 => Y)
    s.size (fun _ => c.avoid s) e
  exact sub 0

private theorem notLow (s : Payload w) (c : Clean A) (h : Enters (unary B w) H) :
    ¬ Enters H (low A) := fun e => (lowClean c).avoid s (into h e)

private theorem inside (X : Bi) : Enters X (wrap X) :=
  rootChild (a:=arms (EChain.tag 2) (fun _ : Fin 1 => X)) 1

theorem reflect (s : Payload w) {i j : Form w u} (e : Enters i.out j.out) :
    Enters i.old j.old := by
  cases i with
  | clean X b c =>
    cases j with
    | clean => exact MixedLow.reflect e
    | root | stem | twin => exact into (MixedLow.insert _) e
    | one => exact lowToOne s b e
    | many m => exact lowToMany s m b e
  | root =>
    cases j with
    | clean X _ c => exact (notLow s c (EChain.self _) e).elim
    | root | stem | twin => exact e
    | one => exact T5Wide.pairMark _ _
    | many m => exact into (SevenArms.up _) (Multi.stem s m)
  | stem =>
    cases j with
    | clean X _ c => exact (notLow s c (SevenArms.up _) e).elim
    | root | stem | twin => exact e
    | one => exact pairStem _ _
    | many m => exact Multi.stem s m
  | twin =>
    cases j with
    | clean X _ c => exact (notLow s c (T5Wide.pairMark _ _) e).elim
    | root | stem | twin => exact e
    | one Y c =>
      exact ((wrapClean c).avoid s (pairCmp s (wrapClean c) e)).elim
    | many m =>
      exact ((Multi.clean s m).avoid s (pairToTwo s (hasRoot _) (Multi.clean s m) e)).elim
  | one X c =>
    cases j with
    | clean Y _ k => exact (notLow s k (T5Wide.pairMark _ _) e).elim
    | root | stem | twin => exact into (pairMono _ (inside X)) e
    | one Y k => exact pairMono _ (wrapOrder (pairCmp s (wrapClean k) e))
    | many m =>
      exact (Multi.avoid s m (into (tagIn X) (pairToTwo s (wrapBlue X) (Multi.clean s m) e))).elim
  | many m =>
    have nope : ¬ Enters (two (unary B w) m.code) (pair (unary B w) (unary B w)) :=
      noPair s.size id
    cases j with
    | clean Y _ k =>
      exact (notLow s k (into (SevenArms.up _) (twoStem _ _)) e).elim
    | root => exact (nope (into e (T5Wide.pairMark _ _))).elim
    | stem => exact (nope (into e (pairStem _ _))).elim
    | twin => exact (nope e).elim
    | one Y k => exact (noPair s.size (X:=wrap Y) (fun h => ((wrapClean k).avoid s h).elim) e).elim
    | many r => exact Multi.reflect s (twoCompare s (Multi.blue s m) (Multi.clean s r) e)

#print axioms reflect
end TreeThree.EightFour
