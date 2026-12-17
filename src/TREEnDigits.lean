import TREEn
import SharpFiveDigits
import UnrestrictedDecimal

/-! Monotonicity in the number of colours and the exact number of common trailing digits
(Claude). Uses the uniform identity `TREEn.identity` (this track) and Codex's sharp
decimal lemmas `SharpFive.digitsStable` / `SharpFive.digitsChange` from
`codex/finite-colour-tree-arithmetic` at dfe35a0 (compiled unchanged). -/
namespace TREEnDigits
open TreeResearch StandardTree
open CombReplay (tower)
open TowerResidues (last)

/-- Adding a colour strictly increases TREE: open with a singleton of the new colour,
then replay an optimal game in the old colours one turn later. -/
theorem step (q : Nat) : TREE q+1≤TREE (q+1) := by
  obtain ⟨⟨xs,legal,len⟩,_⟩ := specification q
  have play : TreeLegal 1 (ColourOpening.single (Fin.last q)::xs.map (OpeningEquivalence.includeTree (Fin.last q))) :=
    (OpeningEquivalence.firstColour (Fin.last q) _).mpr ⟨xs,relax legal (by decide),rfl⟩
  have cap := (specification (q+1)).2 _ play
  simp only [List.length_cons,List.length_map,len] at cap
  exact cap

theorem strict {n m : Nat} (lt : n<m) : TREE n<TREE m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h|rfl
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_trans (Nat.le_succ _) (step m))
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (step n)

theorem towerStrict {a b : Nat} (lt : a<b) : tower a<tower b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have up : tower b<tower (b+1) := Nat.lt_two_pow_self
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h|rfl
    · exact Nat.lt_trans (ih h) up
    · exact up

theorem towerMono {a b : Nat} (le : a≤b) : tower a≤tower b := by
  rcases Nat.lt_or_eq_of_le le with h|rfl
  · exact Nat.le_of_lt (towerStrict h)
  · exact Nat.le_refl _

/-- Heights increase strictly with the number of colours. -/
theorem heightStrict {r s : Nat} (lt : r<s) : TREEn.w r<TREEn.w s := by
  have hr := TREEn.identity r
  have hs := TREEn.identity s
  have t := strict (show r+3<s+3 by omega)
  rw [hr.2,hs.2] at t
  apply Nat.lt_of_not_le; intro le
  have := towerMono (show TREEn.w s-3≤TREEn.w r-3 by omega)
  unfold last at t; omega

/-- Every TREE(n), n ≥ 3, ends in the k stable digits of 4·bᵢ−1 for every k ≤ b₂₅₀ − 1.
(The funding gives w ≥ b₂₅₀ + 3; Codex's `fundedDigits` states k ≤ b₂₅₀ − 4.) -/
theorem fundedDigits (n k : Nat) (h : 3≤n) (bound : k+1≤tower 250) :
    TREE n%10^k=last (k+1)%10^k := by
  obtain ⟨r,rfl⟩ : ∃ r, n=r+3 := ⟨n-3,by omega⟩
  obtain ⟨fund,eq⟩ := TREEn.identity r
  rw [eq]; exact SharpFive.digitsStable k _ (by omega)

/-- **Exact agreement.** For 3 ≤ n < m, TREE(n) and TREE(m) agree modulo 10^k exactly when
k ≤ w(n) − 4, where TREE(n) = 4·b_{w(n)−3} − 1. -/
theorem commonDigits (r s : Nat) (lt : r<s) (k : Nat) :
    TREE (r+3)%10^k=TREE (s+3)%10^k ↔ k+4≤TREEn.w r := by
  obtain ⟨fr,er⟩ := TREEn.identity r
  obtain ⟨fs,es⟩ := TREEn.identity s
  have hw := heightStrict lt
  have big := TowerResidues.grow 250
  rw [er,es]
  constructor
  · intro same
    apply Nat.le_of_not_lt; intro small
    let a := TREEn.w r-3
    have ak : a≤k := by dsimp [a]; omega
    have dv : 10^a ∣ 10^k := Nat.pow_dvd_pow 10 ak
    have m1 : last (TREEn.w r-3)%10^a=last (TREEn.w s-3)%10^a := by
      rw [←Nat.mod_mod_of_dvd _ dv,same,Nat.mod_mod_of_dvd _ dv]
    have m2 : last (TREEn.w s-3)%10^a=last (a+1)%10^a := SharpFive.digitsStable a _ (by dsimp [a]; omega)
    have change := SharpFive.digitsChange (a-1)
    rw [show a-1+2=a+1 by dsimp [a]; omega,show a-1+1=a by dsimp [a]; omega] at change
    exact change (m2.symm.trans m1.symm)
  · intro le
    rw [SharpFive.digitsStable k _ (by omega),SharpFive.digitsStable k (TREEn.w s-3) (by omega)]

/-- Hence TREE(3) and TREE(4) share exactly w(3) − 4 ≥ b₂₅₀ − 1 trailing digits. -/
theorem threeFour (k : Nat) : TREE 3%10^k=TREE 4%10^k ↔ k+4≤TREEn.w 0 :=
  commonDigits 0 1 (by decide) k

/-- Consistency with the published TREE(3) route: the q-colour argument at r = 0 yields
exactly the height `OuterAbsorption.w` of the original proof. -/
theorem sameHeight : TREEn.w 0=OuterAbsorption.w := by
  have mine := TREEn.identity 0
  have theirs := UnrestrictedDecimal.identity
  have big := TowerResidues.grow 250
  have e : last (TREEn.w 0-3)=last (OuterAbsorption.w-3) := mine.2.symm.trans theirs.2
  unfold last at e
  have pos1 := TowerResidues.grow (TREEn.w 0-3)
  have pos2 := TowerResidues.grow (OuterAbsorption.w-3)
  have t : tower (TREEn.w 0-3)=tower (OuterAbsorption.w-3) := by omega
  have h : TREEn.w 0-3=OuterAbsorption.w-3 := by
    rcases Nat.lt_trichotomy (TREEn.w 0-3) (OuterAbsorption.w-3) with lt|eq|gt
    · exact absurd t (Nat.ne_of_lt (towerStrict lt))
    · exact eq
    · exact absurd t (Nat.ne_of_gt (towerStrict gt))
  have := theirs.1; have := mine.1
  omega

#print axioms sameHeight
#print axioms step
#print axioms strict
#print axioms heightStrict
#print axioms fundedDigits
#print axioms commonDigits
#print axioms threeFour
end TREEnDigits
