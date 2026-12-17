import TreeThree.BinCode
import TREEn

/-!
After pruning an oversized survivor down to the four-vertex star,
the clock has reached 2h−3. A fixed binary marker with a two-fork
payload supplies enough turns for the additive replacement overhead.
-/
namespace TreeThree.BinWarm
open NativeBranches NativeComb TreeResearch
open SortedSupply (E)
open CombReplay (tower)
open ControlledTriple (Triple degree below)
open FundingTail (source)

private theorem runway {h K D : Nat} (big : 4096 ≤ h)
    (tags : K ≤ E 4 (6*h+10)) (width : D ≤ E 4 (6*h+10)) :
    h+1+(2*h+K+2*D+4) < tower (h-13+1) := by
  have index := TowerResidues.grow (h-18)
  have lin := CombBudget.linear h big
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show h/16 ≤ tower (h-18) by omega)
  have base : 6*h+10 ≤ tower (h-17) := by
    rw [show h-17=h-18+1 by omega]
    change _ ≤ 2^(tower (h-18))
    omega
  have high := OuterReserveBudget.baseLE 4 (6*h+10)
  have next := OuterReserveBudget.expLinear (by omega : 4096 ≤ E 4 (6*h+10))
  apply Nat.lt_of_lt_of_le _ (CombBudget.mono (by omega : h-17+5 ≤ h-13+1))
  apply Nat.lt_of_lt_of_le _ (OuterReserveBudget.levels base 5)
  rw [show 5=4+1 by decide,SortedSupply.expStep]
  omega

private theorem payloadCost (p : Mono) (x : Triple) :
    (real (BinCode.P p (source x))).n = (p.nodes.length+10) + degree x := by
  have size : (source x).nodes.length = 5 + degree x := TerminalAssembly.cost x
  change (BinCode.P p (source x)).nodes.length = _
  rw [BinCode.sizeP,size]
  omega

private theorem payloadOrder {p : Mono} {x y : Triple} (avoid : ¬ Enters p (source y))
    (e : Nonempty (Embedding (real (BinCode.P p (source x)))
      (real (BinCode.P p (source y))))) : below x y := by
  have hit := BinCode.pp avoid ((NativeBranches.exact ..).mpr e)
  exact (TerminalAssembly.order x y).mp ((NativeBranches.exact ..).mp hit)

set_option exponentiation.threshold 1200
theorem warm {h K D : Nat} {p : Mono} (large : 2^999 ≤ h) (sz : p.nodes.length ≤ h)
    (tags : K ≤ SortedSupply.E 4 (6*h+10)) (width : D ≤ SortedSupply.E 4 (6*h+10))
    (avoid : ∀ x : ControlledTriple.Triple, ¬Enters p (FundingTail.source x)) :
    ∃ xs : List ControlledTriple.Triple,
      TreeLegal (2*h-3) (xs.map (fun x => real (BinCode.P p (FundingTail.source x)))) ∧
      h+1+(2*h+K+2*D+4) < 2*h-3+xs.length := by
  have big := OuterHistory.startBig large
  obtain ⟨xs,legal,len⟩ := ControlledTriple.candidate (p.nodes.length+10) (h-13)
  have ok : TreeLegal (p.nodes.length+10+(h-13))
      (xs.map (fun x => real (BinCode.P p (source x)))) :=
    TreeResearch.transfer (fun x => real (BinCode.P p (source x)))
      (fun e => payloadOrder (avoid _) e) (fun x => (payloadCost p x).le) legal
  have bound := runway big tags width
  exact ⟨xs,TreeResearch.relax ok (by omega),by omega⟩

#print axioms warm
end TreeThree.BinWarm
