import TreeThree.GreenStem

/-! The three sharp classes of binary trees used after the ternary star. -/

namespace TreeThree.WeakPaths
open NativeBranches (Enters)
open NativeComb (Mono leaf)
open CompilerMarkers (pair)
open GreenStem (path branch)

def Same (X Y : Mono) := Enters X Y ∧ Enters Y X

def Path (X : Mono) := ∃ a, Same (path a) X

def One (X : Mono) := ∃ a b c, b ≤ c ∧ Same (branch a b c) X

def Three (X : Mono) :=
  (∃ a b c, a ≤ 1 ∧ b ≤ c ∧ Same (branch a b c) X) ∨
  ∃ b c, b ≤ c ∧ Same (pair leaf (branch 0 b c)) X

def WithLine (X : Mono) :=
  (∃ a b c, a ≤ 1 ∧ b ≤ c ∧ Same (branch a b c) X) ∨
  (∃ j, Same (pair (path j) (pair leaf leaf)) X) ∨
  Same (pair (pair leaf leaf) (pair leaf leaf)) X

end TreeThree.WeakPaths
