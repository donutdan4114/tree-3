import TreeThree.WeakBlock

/-! Focused review of the weak tree(3) result and its use in TREE(3).
The statement below spells out the rules without any project maximum
function, case classification, move generator or native tree encoding. -/
open FriedmanOrderBridge (Rooted IsInf TREE)
open TreeResearch (Tree TreeLegal)

def CanPlay (m : Nat) : Prop :=
  ∃ T : Fin m → Rooted 1,
    (∀ i, (T i).n ≤ i.val+1+3) ∧
    ∀ i j, i.val < j.val →
      ¬ ∃ f : Fin (T i).n → Fin (T j).n, Function.Injective f ∧
        (∀ x y, (T i).anc x y → (T j).anc (f x) (f y)) ∧
        ∀ x y z, IsInf (T i) x y z → IsInf (T j) (f x) (f y) (f z)

theorem exactWeakThree : CanPlay 844424930131960 ∧
    ∀ m, CanPlay m → m ≤ 844424930131960 :=
  TreeThree.WeakIndexed.three

theorem adjacentSizes {xs : List (Tree 3)} (ok : TreeLegal 1 xs) (longest : xs.length = TREE 3) :
    (xs.map Tree.n)[844424930131970]? = some 9 ∧
    (xs.map Tree.n)[844424930131971]? = some 844424930131972 :=
  TreeThree.WeakBlock.jump ok longest

#print FriedmanOrderBridge.Rooted
#print FriedmanOrderBridge.IsInf
#print CanPlay
#check exactWeakThree
#print axioms exactWeakThree
#check adjacentSizes
#print axioms adjacentSizes
