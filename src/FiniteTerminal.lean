import UnrestrictedDecimal

/-! The verified, colour-free tail of the extremal calculation, with its
initial turn supplied as an argument instead of the particular TREE(3) turn. -/
namespace FiniteTerminal
set_option exponentiation.threshold 1200
open TreeResearch StandardTree GlobalExchange CombLevels CombReplay

theorem towerStart : 2^999 ≤ tower 250 := by
  have g := TowerResidues.grow 248
  have step (n k : Nat) (h : k≤tower n) : 2^k≤tower (n+1) :=
    Nat.pow_le_pow_right (by decide : 0<2) h
  exact step 249 999 (Nat.le_trans (by decide : 999≤2^10) (step 248 10 (by omega)))

/-- An attained one-colour tail suffices for every input, including an input
which is itself the maximum of another tree game. -/
theorem finish (s : Nat) (fund : tower 250≤s) :
    ∃ w, s≤w ∧ s+peak s (fun _ : Tree 1 => True)=4*tower (w-3) := by
  let u := s+peak s OuterAbsorption.Noncomb
  let w := u+peak u ThreeOrMore
  have hs : 2^999≤s := Nat.le_trans towerStart fund
  have hsu : s≤u := Nat.le_add_right ..
  have huw : u≤w := Nat.le_add_right ..
  have hu : 4096≤u := Nat.le_trans DecimalReduction.magnitude (Nat.le_trans fund hsu)
  have hw := Nat.le_trans hu huw
  have c1 := GlobalComb.exchange s hs
  have c2 := VerifiedCombExchange.finalC2 u hu
  change peak u Full=peak u ThreeOrMore+peak w TerminalAssembly.AtMostTwo at c2
  have c3 := TerminalAssembly.terminal DynamicLex.antichainBound (by omega : 5≤w)
    (VerifiedFinalExchange.finalExchange w hw)
  refine ⟨w,Nat.le_trans hsu huw,?_⟩
  rw [c1]
  change s+(peak s OuterAbsorption.Noncomb+peak u Full)=_
  rw [c2]
  dsimp [w,u] at c3 ⊢; omega

#print axioms finish
end FiniteTerminal
