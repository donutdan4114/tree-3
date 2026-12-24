import TreeThree.TenFinal

/-! The two widths surviving the forced fifth leaf, with the
four-vertex branch excluded from the count. -/
namespace TreeThree.Eleven
open TreeResearch GlobalExchange
open NativeBranches FundingShapes EJ
open Small (E)
open MarkedNext (Wide SameTree)
open T5 (arms frame)
open Greens (gs)
open Phase (Best)

variable {p Y T U V : Small.Bi} {w : Bi} {xs ys : List Small.Bi} {t n : Nat}

def Triple (w : Bi) (T : Small.Bi) := ∃ us : Fin 3 → Bi, (∀ i, ¬Has (us i)) ∧
  SameTree (frame (unary B w) us) T

def Quad (w : Bi) (T : Small.Bi) := ∃ us : Fin 4 → Bi, (∀ i, ¬Has (us i)) ∧
  SameTree (frame (unary B w) us) T

def Target (w : Bi) := frame (unary B w) NineQuad.edges

end TreeThree.Eleven
