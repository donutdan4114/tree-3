import TreeThree.NineForms
import TreeThree.NinePack
import TreeThree.NinePrefix

/-! Order reflection across all cases, including interleaved unmarked
moves. The expensive single-arm code keeps the entire old tree. -/
namespace TreeThree.Nine
open NativeBranches FundingShapes
open EJ (Has into hasRoot rootChild)
open Shift (Clean Payload)
open T5 (frame arms pair)
open Mixed (low)
open EightFour (pairStem pairMono two twoStem twoCompare pairToTwo noPair lowClean)

variable {w M A X Y H : Bi} {p q : Small.Bi}

theorem fee (s : Payload w) (h : Marker M) (i : Form w M) :
    i.out.nodes.length ≤ i.old.nodes.length + 11 := by
  cases i with
  | clean => rw [Form.out,Form.old,MixedLow.size]; omega
  | root | stem | twin => exact Nat.le_add_right _ _
  | one X c =>
    rw [Form.old,Form.out,T5Wide.pairSize s.size,T5Wide.pairSize s.size]
    have := shieldFee h X
    omega
  | many m => rw [Form.out,EightFour.twoSize s.size]; exact Pack.size h s m

theorem valid (r : Shift.Order p q w) (h : Marker M) (i : Form w M) :
    Allowed p q w (real i.out) := by
  cases i with
  | clean X b c =>
    refine ⟨EightFour.lowValid r c b,fun e => (lowClean c).avoid r.payload ?_⟩
    exact into (MixedOrder.main _) ((NativeBranches.exact ..).mpr
      (show Small.E (real (EightCover.shape (unary B w) .bgg)) (real (low X)) from e))
  | root =>
    refine ⟨ShiftGood.valid r .root,fun e => ?_⟩
    exact MixedOrder.larger r.payload.size _ ((NativeBranches.exact ..).mpr e)
  | stem =>
    have good := NineTime.pure (ys:=Greens.gs 0) r (fun i => i.elim0)
    rw [frame,zero] at good
    exact good
  | twin =>
    have good := NineTime.blue r (X:=unary B w) (hasRoot _) (.inr rfl)
      (ys:=Greens.gs 0) (fun i => i.elim0) (by decide)
    rw [zero] at good
    exact good
  | one X c =>
    have good := NineTime.blue r (shieldBlue h X) (.inl (shieldClean h c))
      (ys:=Greens.gs 0) (fun i => i.elim0) (by decide)
    rw [zero] at good
    exact good
  | many m =>
    exact NineTime.blue r (Pack.blue h m) (.inl (Pack.clean h m))
      (ys:=fun _ : Fin 1 => leaf C) (fun _ => Eight.green) (by decide)

theorem separate (s : Payload w) (h : Marker M) (i : Form w M)
    (n : A ∈ NinePrefix.front (unary B w)) : ¬ Enters A i.out := by
  cases i with
  | clean X _ c => exact fun e => (lowClean c).avoid s (into (NinePrefix.mark n) e)
  | root => exact NinePrefix.root s n
  | stem => exact NinePrefix.single s n
  | twin => exact NinePrefix.pair s n id
  | one X c => exact NinePrefix.pair s n (fun e => ((shieldClean h c).avoid s e).elim)
  | many m => exact NinePrefix.two s n (Pack.clean h m)

theorem lowToMany (s : Payload w) (h : Marker M) (m : Pack w M) (b : Has A)
    (e : Enters (low A) (two (unary B w) m.code)) : Enters A m.orig := by
  obtain ⟨i,d⟩ := MixedLow.dive (xs:=fun _ : Fin 1 => leaf C) (fun _ => Eight.green) e
  cases i using Fin.cases with
  | zero => exact (Eight.tooBig b s.size.le d).elim
  | succ i =>
    cases i using Fin.cases with
    | zero => exact Pack.reach h s m b d
    | succ j => exact (Eight.tooBig b (X:=leaf C) (by decide) d).elim

private theorem pairCmp (s : Payload w) (c : Clean Y)
    (e : Enters (pair (unary B w) X) (pair (unary B w) Y)) : Enters X Y := by
  obtain ⟨f,_,sub⟩ := MixedOrder.frameMatch (xs:=fun _ : Fin 1 => X) (ys:=fun _ : Fin 1 => Y)
    s.size (fun _ => c.avoid s) e
  exact sub 0

private theorem notLow (s : Payload w) (c : Clean A) (h : Enters (unary B w) H) :
    ¬ Enters H (low A) := fun e => (lowClean c).avoid s (into h e)

theorem reflect (s : Payload w) (h : Marker M) {i j : Form w M} (e : Enters i.out j.out) :
    Enters i.old j.old := by
  cases i with
  | clean X b c =>
    cases j with
    | clean => exact MixedLow.reflect e
    | root | stem | twin => exact into (MixedLow.insert _) e
    | one => exact lowToOne s h b e
    | many m => exact lowToMany s h m b e
  | root =>
    cases j with
    | clean X _ c => exact (notLow s c (EChain.self _) e).elim
    | root | stem | twin => exact e
    | one => exact T5Wide.pairMark _ _
    | many m => exact into (SevenArms.up _) (packStem m)
  | stem =>
    cases j with
    | clean X _ c => exact (notLow s c (SevenArms.up _) e).elim
    | root | stem | twin => exact e
    | one => exact pairStem _ _
    | many m => exact packStem m
  | twin =>
    cases j with
    | clean X _ c => exact (notLow s c (T5Wide.pairMark _ _) e).elim
    | root | stem | twin => exact e
    | one Y c =>
      exact ((shieldClean h c).avoid s (pairCmp s (shieldClean h c) e)).elim
    | many m =>
      exact ((Pack.clean h m).avoid s (pairToTwo s (hasRoot _) (Pack.clean h m) e)).elim
  | one X c =>
    cases j with
    | clean Y _ k => exact (notLow s k (T5Wide.pairMark _ _) e).elim
    | root | stem | twin => exact into (pairMono _ (inside M X)) e
    | one Y k => exact pairMono _ (shieldOrder (pairCmp s (shieldClean h k) e))
    | many m =>
      exact (Pack.avoid h m (into (T5Wide.pairMark (FundingShapes.stem C 4 M) X) (pairToTwo s (shieldBlue h X) (Pack.clean h m) e))).elim
  | many m =>
    have nope : ¬ Enters (two (unary B w) m.code) (pair (unary B w) (unary B w)) :=
      noPair s.size id
    cases j with
    | clean Y _ k =>
      exact (notLow s k (into (SevenArms.up _) (twoStem _ _)) e).elim
    | root => exact (nope (into e (T5Wide.pairMark _ _))).elim
    | stem => exact (nope (into e (pairStem _ _))).elim
    | twin => exact (nope e).elim
    | one Y k => exact (noPair s.size (X:=shield M Y) (fun hit => ((shieldClean h k).avoid s hit).elim) e).elim
    | many r => exact Pack.reflect h s (twoCompare s (Pack.blue h m) (Pack.clean h r) e)

#print axioms reflect
end TreeThree.Nine
