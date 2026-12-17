import MonomialShadow
import Mathlib.Data.Finset.Sort

namespace GeneralLex
open MonomialShadow
attribute [-instance] instDecidableEqFin

def degree (x : Exps k) := (List.ofFn x).sum

def leLex (x y : Exps k) := List.ofFn x ≤ List.ofFn y

def Homogeneous (d : ℕ) (F : Family k) := ∀ x ∈ F, degree x = d

def Top (d : ℕ) (L : Family k) := Homogeneous d L ∧
  ∀ x ∈ L, ∀ y, degree y = d → leLex x y → y ∈ L

def Macaulay (k : ℕ) := ∀ {d : ℕ} (F L : Family k), Homogeneous d F → Top d L →
  L.card ≤ F.card → (upper L).card ≤ (upper F).card

end GeneralLex
