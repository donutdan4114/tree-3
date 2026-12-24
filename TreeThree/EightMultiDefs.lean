import TreeThree.EightValid
import TreeThree.EightLow

/-! Code the side forests left by the two mixed prohibitions.
When green above blue is forbidden each blue side is a tag.
When blue above green is forbidden all blue vertices are leaves. -/
namespace TreeThree.Eight
open NativeBranches FundingShapes EJ
open EightCover (Candidate)
open T5 (arms frame)

def TagSide (w : Bi) : Option Bi → Prop
  | none => True
  | some x => Has x ∧ ¬ Enters (unary C (leaf B)) x ∧ (Shift.Clean x ∨ x = unary B w)

inductive Multi (w : Bi) : Candidate → Type where
  | gb {n : Nat} (xs : Fin n → Bi) (clear : ∀ i, ¬ Has (xs i))
      (x : Option Bi) (ok : TagSide w x) : Multi w .gb_g
  | bg {u : Candidate} (which : u=.bg_g ∨ u=.gg_g) {n : Nat}
      (xs : Fin n → Bi) (ok : ∀ i, Shift.Clean (xs i))
      (one : ∀ i j, Has (xs i) → Has (xs j) → i=j)
      (clear : ∀ i, ¬ Enters (EChain.tag 2) (xs i) ∧
        ¬ Enters (unary C (EChain.tag 1)) (xs i)) : Multi w u

namespace Multi
variable {w : Bi} {u : Candidate}

def charge : Option Bi → Nat
  | none => 0
  | some x => x.nodes.length

def bunch (x : Option Bi) := graft C (fun _ : Fin (charge x + 1) => leaf B)

def orig : Multi w u → Bi
  | .gb xs _ none _ => frame (unary B w) xs
  | .gb xs _ (some x) _ => frame (unary B w) (arms x xs)
  | .bg _ xs _ _ _ => frame (unary B w) xs

def code : Multi w u → Bi
  | .gb xs _ x _ => frame (bunch x) xs
  | .bg _ xs _ _ _ => frame (EChain.tag 1) xs

end Multi
end TreeThree.Eight
