import proofs.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-! A partition presented by its positive row lengths in arbitrary
order. Containment asks for an injection matching rows by size. -/
namespace TreeThree.Young
open TreeResearch

structure Part where
  n : Nat
  row : Fin n → Nat
  pos : ∀ i, 1 ≤ row i

def below (p q : Part) :=
  ∃ f : Fin p.n → Fin q.n, Function.Injective f ∧ ∀ i, p.row i ≤ q.row (f i)

def mass (p : Part) := ((List.finRange p.n).map p.row).sum

abbrev Play := Legal below mass

end TreeThree.Young
