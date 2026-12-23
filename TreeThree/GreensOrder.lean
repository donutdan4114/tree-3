import TreeThree.GreensFront

/-! Comparisons of marked trees in the green-green case.
The distinguished arm can occur twice. If a comparison dives into either
copy, the entire source would have to embed in the four-vertex tag.
For an aligned comparison we cancel just one copy and recover the
remaining side by its inability to enter a leaf. -/
namespace TreeThree.GreensOrder
open NativeBranches FundingShapes
open EJ (Has into)
open SevenArms (up)
open Greens
open Mixed (tip)
open MixedOrder (Fits frameEnter larger main)
open T5 (arms frame high)

variable {z X Y : Bi} {n m : Nat}

theorem hasUnary (h : Has (unary C X)) : Has X := (EJ.hasNode.mp h).choose_spec

theorem cancelUnary (e : Enters (unary C X) (unary C Y)) : Enters X Y := by
  rcases (constructorLaw ..).mp e with ⟨_,_,_,sub⟩|⟨_,dive⟩
  · exact sub 0
  exact into (up _) dive

theorem decoratedOrder (e : Enters (decorate X) (decorate Y)) : Enters X Y := by
  by_cases b : Has Y
  · by_cases a : Has X
    · simpa only [decorate,if_pos a,if_pos b] using e
    simp only [decorate,if_neg a,if_pos b] at e
    exact into (into (up X) (up _)) e
  by_cases a : Has X
  · simp only [decorate,if_pos a,if_neg b] at e
    exact (b (hasUnary (hasUnary (into a e)))).elim
  simp only [decorate,if_neg a,if_neg b] at e
  exact cancelUnary (cancelUnary e)

theorem notTip (X : Bi) : ¬ Enters (decorate X) tip := by
  intro e
  by_cases a : Has X
  · simp only [decorate,if_pos a] at e
    exact EJ.noGreen (hasUnary (into a e))
  simp only [decorate,if_neg a] at e
  have le : (high X).nodes.length ≤ 2 := EChain.mono e
  rw [T5.high,T5.unarySize,T5.unarySize] at le
  have : 0 < X.nodes.length := List.length_pos_of_mem X.root
  omega

theorem notLeaf (X : Bi) : ¬ Enters (decorate X) (leaf C) :=
  fun e => notTip X (into e (up _))

theorem tipNotLeaf : ¬ Enters tip (leaf C) :=
  fun e => (by decide : ¬ 2 ≤ 1) (EChain.mono e)

theorem tipLimit (blue : Has z) : Enters z tip → Enters tip z :=
  fun e => (EJ.noGreen (hasUnary (into blue e))).elim

theorem compare (sz : z.nodes.length = 4) (blue : Has z)
    (limit : Enters z Y → Enters Y z) (heavy : ¬ Enters X (leaf C))
    (e : Enters (frame z (arms X (gs n))) (frame z (arms Y (gs m)))) :
    n ≤ m ∧ Enters X Y := by
  have fit : Fits (arms X (gs n)) (arms Y (gs m)) := by
    rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,dive⟩
    · exact MixedOrder.cancel (z:=z) ⟨f,fun {_ _} => inj _ _,sub⟩
    cases i using Fin.cases with
    | zero => exact (larger sz _ dive).elim
    | succ j =>
      cases j using Fin.cases with
      | zero => exact (larger sz _ (into dive (limit (into (main _) dive)))).elim
      | succ k => exact (EJ.noGreen (into blue (into (main _) dive))).elim
  refine ⟨Nat.le_of_succ_le_succ fit.le,?_⟩
  obtain ⟨f,_,sub⟩ := fit
  have sc := sub 0
  rw [T5.main] at sc
  cases eq : f 0 using Fin.cases with
  | zero => rw [eq,T5.main] at sc; exact sc
  | succ j => rw [eq,T5.slot] at sc; exact (heavy sc).elim

theorem bareBare (h : n ≤ m) : Fits (bs n) (bs m) :=
  ⟨Fin.castLE h,fun _ _ e => Fin.ext (congrArg (Fin.val (n:=m)) e),fun _ => EChain.self _⟩

theorem bareSide (h : n ≤ m) (Y : Bi) : Fits (bs n) (arms Y (bs m)) :=
  ⟨fun i => (Fin.castLE h i).succ,
    fun _ _ e => Fin.ext (congrArg (Fin.val (n:=m)) (Fin.succ_inj.mp e)),fun _ => EChain.self _⟩

theorem sideSide (h : n ≤ m) (e : Enters X Y) : Fits (arms X (bs n)) (arms Y (bs m)) := by
  refine ⟨Fin.castLE (Nat.succ_le_succ h),fun _ _ eq => Fin.ext (congrArg (Fin.val (n:=m+1)) eq),?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact e
  | succ j => exact EChain.self _

theorem reflect {p q : Small.Bi} {a w y : Bi} (s : T5.Setup p q a (unary B w) y)
    (x u : Marked (unary B w)) (cmp : Enters (code x) (code u)) :
    Enters (old x) (old u) := by
  cases x with
  | root =>
    cases u with
    | root => exact cmp
    | bare | side => exact main _
  | bare n =>
    cases u with
    | root => exact (larger s.size (arms tip (gs n)) cmp).elim
    | bare m =>
      exact frameEnter (bareBare (compare s.size s.blue (tipLimit s.blue) tipNotLeaf cmp).1) _
    | side m Y _ limit =>
      exact frameEnter (bareSide (compare s.size s.blue (GreensFront.limit s.blue limit) tipNotLeaf cmp).1 Y) _
  | side n X _ _ =>
    cases u with
    | root => exact (larger s.size (arms (decorate X) (gs n)) cmp).elim
    | bare m =>
      exact (notTip X (compare s.size s.blue (tipLimit s.blue) (notLeaf X) cmp).2).elim
    | side m Y _ limit =>
      obtain ⟨h,e⟩ := compare s.size s.blue (GreensFront.limit s.blue limit) (notLeaf X) cmp
      exact frameEnter (sideSide h (decoratedOrder e)) _

#print axioms compare
#print axioms reflect
end TreeThree.GreensOrder
