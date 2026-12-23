import TreeThree.OpeningFour

/-! The next turn after the optimal D opening. These fifteen candidates
in the colour game include all legal smaller plays up to enlargement. -/
namespace TreeThree.DFour
open TreeResearch GlobalExchange Small Opening Alphabet
open OpeningHC (D)
open OpeningFour (four)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def paths := [four .path 0 1 1 1, four .path 1 0 1 1, four .path 1 1 0 1, four .path 1 1 1 0]
def stems := [four .stem 0 1 1 1, four .stem 1 1 0 0, four .stem 1 1 0 1]
def stars := [four .star 1 0 0 0, four .star 1 0 0 1, four .star 1 0 1 1]
def bent := [four .bent 1 0 0 1, four .bent 1 0 1 0, four .bent 1 0 1 1,
  four .bent 1 1 0 1, four .bent 1 1 1 0]
def menu : List Bi := paths ++ stems ++ stars ++ bent

theorem length : menu.length = 15 := rfl

def span := Fourth.span D menu
def eligible := Fourth.eligible D

theorem certified : menu.all eligible = true := by decide +kernel

elab "smallMapsForD" : term => pure (Lean.toExpr ((symbols 2 3).map (Fourth.suggest D menu)))
elab "largeMapsForD" : term => pure (Lean.toExpr ((rooted 2 3).map (Fourth.suggest D menu)))

theorem small : (symbols 2 3).all span = true :=
  Fourth.audited D menu (hs:=smallMapsForD) (by decide +kernel)
theorem large : (rooted 2 3).all span = true :=
  Fourth.audited D menu (hs:=largeMapsForD) (by decide +kernel)

theorem valid {P : Bi} (m : P ∈ menu) : P.n = 4 ∧ after hit D P :=
  Fourth.valid certified m

theorem cover {T : Bi} (size : T.n ≤ 4) (h : after hit D T) :
    ∃ P ∈ menu, E T P := Fourth.cover small large size h

noncomputable def residual (P : Bi) := peak 5 (fun T => after hit D T ∧ ¬ E P T)

theorem split (n : Nat) :
    score hit D ≤ n ↔ ∀ P ∈ menu, 1 + residual P ≤ n :=
  Fourth.split valid cover n

#print axioms valid
#print axioms cover
#print axioms split
end TreeThree.DFour
