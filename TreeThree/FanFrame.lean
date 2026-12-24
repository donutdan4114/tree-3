import TreeThree.FanLift

/-! The high slots precede an optional header and the remaining tips. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open NativeComb (Mono leaf ident compose leafAt push)
open NativeBranches (graft real Enters constructorLaw)
open NativeAddresses (present)
open CompilerMarkers (marker pair pairKids enterChild embSize)
open MarkerRank (stem unary)
open BinSaturation (packed)
variable {n m d j k h : Nat} {S T U V : Mono} {f : Fin m → Mono}

variable {r a l t : Nat} {G : Fin r → Mono} {H B C Z : Mono}

def Mode (n a k r : Nat) := (k=n ∧ r=a-1) ∨ (k+1=n ∧ r=k ∧ a<n)

def row (k : Nat) (G : Fin r → Mono) (H : Mono) (i : Fin k) :=
  if h : i.val < r then G ⟨i.val,h⟩ else if i.val = r then H else leaf

def frame (k : Nat) (G : Fin r → Mono) (H : Mono) := graft 0 (row k G H)

theorem rowIn {i : Fin k} (hi : i.val < r) :
    row k G H i = G ⟨i.val,hi⟩ := dif_pos hi

theorem rowEnd {i : Fin k} (hi : i.val = r) : row k G H i = H := by
  simp [row,hi]

theorem rowOut {i : Fin k} (hi : r < i.val) : row k G H i = leaf := by
  simp [row,Nat.not_lt_of_ge hi.le,ne_of_gt hi]

theorem highSlot {i : Fin k} (miss : ¬ Enters C H)
    (hit : Enters C (row k G H i)) : i.val < r := by
  by_contra bad
  apply miss
  by_cases eq : i.val = r
  · rwa [rowEnd eq] at hit
  rw [rowOut (by omega)] at hit
  exact compose hit (leafAt _)

#print axioms rowIn
#print axioms rowEnd
#print axioms rowOut
#print axioms highSlot
end TreeThree.FanCut
end
