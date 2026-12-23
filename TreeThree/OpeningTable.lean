import TreeThree.Fourth
import TreeThree.OpeningTwo

/-! Opening E₀. A complete four-vertex continuation table, up to moving
the root to address zero. All embeddings are for unordered meet trees. -/
namespace TreeThree.OpeningFour
open TreeResearch GlobalExchange Small Opening Alphabet
open OpeningHC (D E₀)
open FriedmanOrderBridge (TREE)

inductive Shape
  | path | star | stem | bent

private def meet4 (s : Shape) (i j : Fin 4) : Fin 4 :=
  if i = j then i else match s with
  | .path => if i.val ≤ j.val then i else j
  | .star => 0
  | .stem => if i = 0 ∨ j = 0 then 0 else 1
  | .bent => if i.val ≥ 2 ∧ j.val ≥ 2 then 2 else 0

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- In the bent fork the longer arm occupies addresses 2 and 3. -/
def four (s : Shape) (a b c d : Bit) : Bi where
  n := 4
  nonempty := by decide
  colour i := if i=0 then a else if i=1 then b else if i=2 then c else d
  meet := meet4 s
  idem := by cases s <;> decide
  comm := by cases s <;> decide
  assoc := by cases s <;> decide
  ancestorsLinear := by cases s <;> decide

def chains : List Bi :=
  [four .star 0 0 0 0, four .stem 1 0 0 0, four .path 1 1 0 0, four .path 1 1 1 0,
   four .star 1 0 0 0, four .stem 1 1 0 0, four .bent 1 0 0 0, four .bent 1 0 1 0]
def groupJ : List Bi := [four .star 1 0 0 1, four .star 1 0 1 1]
def groupK : List Bi := [four .bent 1 1 0 0, four .bent 1 0 1 1]
def groupL : List Bi := [four .stem 1 1 0 1, four .bent 1 1 1 0]
def menu := chains ++ groupJ ++ groupK ++ groupL

def span := Fourth.span E₀ menu
def eligible := Fourth.eligible E₀

theorem certified : menu.all eligible = true := by decide +kernel

elab "smallMapsForE" : term => pure (Lean.toExpr ((symbols 2 3).map (Fourth.suggest E₀ menu)))
elab "largeMapsForE" : term => pure (Lean.toExpr ((rooted 2 3).map (Fourth.suggest E₀ menu)))

theorem small : (symbols 2 3).all span = true :=
  Fourth.audited E₀ menu (hs:=smallMapsForE) (by decide +kernel)
theorem large : (rooted 2 3).all span = true :=
  Fourth.audited E₀ menu (hs:=largeMapsForE) (by decide +kernel)

end TreeThree.OpeningFour
