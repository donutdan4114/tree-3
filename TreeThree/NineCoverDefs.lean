import TreeThree.NineTime

/-! The eight remaining forests after the proposed single-arm and
three-vertex-plus-leaf exclusions. Each has side mass four. -/
namespace TreeThree.NineCover
open NativeBranches FundingShapes EJ
open T5 (frame arms)
open EightCover (two three)
open DPrelude (green)
open Small (hit)

inductive Candidate where
  | twin | b_chain | b_fork | bg_gg | gb_gg | gg_gg | gg_g_g | gggg
  deriving DecidableEq

def shape (z : Bi) : Candidate → Bi
  | .twin => T5.pair z z
  | .b_chain => frame z (two (leaf B) (green 2))
  | .b_fork => frame z (two (leaf B) T5.forkTop)
  | .bg_gg => frame z (two (unary B (leaf C)) (green 1))
  | .gb_gg => frame z (two (unary C (leaf B)) (green 1))
  | .gg_gg => frame z (two (green 1) (green 1))
  | .gg_g_g => frame z (three (green 1))
  | .gggg => frame z (Greens.gs 4)

theorem size {z : Bi} (sz : z.nodes.length = 4) (u : Candidate) :
    (shape z u).nodes.length = 9 := by
  cases u with
  | twin => rw [shape,T5Wide.pairSize sz,sz]
  | b_chain | b_fork | bg_gg | gb_gg | gg_gg | gg_g_g | gggg =>
    rw [shape,T5.frameSize sz]
    decide

theorem valid {p Y : Small.Bi} {w : Bi} (r : Shift.Order p Y w) (u : Candidate) :
    Eight.permit hit p Y w .bgg (real (shape (unary B w) u)) := by
  cases u with
  | twin =>
    have h := NineTime.blue r (X:=unary B w) (hasRoot _) (.inr rfl)
      (ys:=Greens.gs 0) (fun i => i.elim0) (by decide)
    have eq : arms (unary B w) (Greens.gs 0) = (fun _ : Fin 1 => unary B w) := by
      funext i
      rw [show i = 0 by omega]
      rfl
    rw [eq] at h
    exact h
  | b_chain =>
    exact NineTime.blue r (ys:=fun _ : Fin 1 => green 2) (EChain.self _) (.inl Eight.cleanB)
      (fun _ => EChain.blue_not_stem _ 2) (by decide)
  | b_fork => exact (EightChain.splitValid r).1
  | bg_gg =>
    exact NineTime.blue r (ys:=fun _ : Fin 1 => green 1) (hasRoot _) (.inl Eight.cleanBG)
      (fun _ => Eight.stem) (by decide)
  | gb_gg =>
    exact NineTime.blue r (ys:=fun _ : Fin 1 => green 1) (SevenArms.up _)
      (.inl (ShiftGood.unitClean Eight.cleanB)) (fun _ => Eight.stem) (by decide)
  | gg_gg =>
    apply NineTime.pure r (ys:=two (green 1) (green 1))
    intro i
    rcases EJPrelude.twoCases i with rfl|rfl <;> exact Eight.stem
  | gg_g_g =>
    apply NineTime.pure r (ys:=three (green 1))
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact Eight.stem
    all_goals exact Eight.green
  | gggg => exact NineTime.pure r (ys:=Greens.gs 4) (fun _ => Eight.green)

#print axioms size
#print axioms valid
end TreeThree.NineCover
