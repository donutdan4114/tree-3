import TreeThree.WeakTreeShape
import TreeThree.DUnique

/-! Cover all legal fifth moves by the six full-size patterns, and
all legal sixth moves after the long unary stem by the seven patterns.
The actual moves may use less than the full budget. -/
namespace TreeThree.WeakTree
open TreeResearch
open NativeBranches (Enters real constructorLaw graft)
open NativeComb (Mono leaf compose ident leafAt)
open CompilerMarkers (pair pairLaw pairKids marker sizePair embSize enterChild)
open MarkerRank (stem unary stemSize intoStem positive)
open BinaryBudget (BinaryCode)
open GreenStem (path branch code double Run)
open Sorted (Triple ordered below cost)
open WeakPaths (Path One Three WithLine)
variable {X Y Z W A D : Mono} {a b c d e f i j k t : Nat} {xs : List Mono}

theorem reverse (h : Enters X Y) (le : Y.nodes.length ≤ X.nodes.length) : Enters Y X := by
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp h
  have eq : (real X).n = (real Y).n := Nat.le_antisymm (embSize h) le
  have bij : Function.Bijective f.f :=
    (Fintype.bijective_iff_injective_and_card f.f).mpr
      ⟨fun _ _ d => f.inj d,by rw [Fintype.card_fin,Fintype.card_fin,eq]⟩
  let g := Equiv.ofBijective f.f bij
  have section_ (x : Fin (real Y).n) : f.f (g.symm x) = x := g.apply_symm_apply _
  apply (NativeBranches.exact ..).mpr
  refine ⟨⟨g.symm,fun {_ _} e => g.symm.injective e,fun _ => Subsingleton.elim _ _,?_⟩⟩
  intro x y
  apply f.inj
  rw [section_,f.infimum,section_,section_]

theorem branchSize (a b c : Nat) : (branch a b c).nodes.length = 3 + a + b + c := by
  rw [branch,stemSize,sizePair,GreenStem.pathSize,GreenStem.pathSize]
  omega

theorem branchMono (x : a ≤ d) (y : b ≤ e) (z : c ≤ f) :
    Enters (branch a b c) (branch d e f) :=
  monoStem x (monoPair (monoPath y) (monoPath z))

theorem pathCap (p : Path X) (fit : X.nodes.length ≤ t+1) : Enters X (path t) := by
  obtain ⟨a,e⟩ := p
  have le := (embSize e.1).trans fit
  rw [GreenStem.pathSize] at le
  exact compose e.2 (monoPath (by omega))

theorem fifth (h : BinaryCode X) (fit : X.nodes.length ≤ 5) :
    Enters X (path 4) ∨ Enters X (branch 0 0 2) ∨ Enters X (branch 0 1 1) ∨
    Enters X (branch 1 0 1) ∨ Enters X tall ∨ Enters X double := by
  by_cases yes : Enters double X
  · exact .inr (.inr (.inr (.inr (.inr (reverse yes fit)))))
  rcases doubleCase h yes with p|⟨a,b,c,k,e⟩
  · exact .inl (pathCap p fit)
  have le := (embSize e.1).trans fit
  rw [branchSize] at le
  right
  by_cases big : 1 ≤ b
  · exact .inr (.inl (compose e.2 (branchMono (by omega) (by omega) (by omega))))
  by_cases zero : a = 0
  · exact .inl (compose e.2 (branchMono (by omega) (by omega) (by omega)))
  right; right
  by_cases small : a = 1
  · exact .inl (compose e.2 (branchMono (by omega) (by omega) (by omega)))
  exact .inr (.inl (compose e.2
    (branchMono (d:=2) (e:=0) (f:=0) (by omega) (by omega) (by omega))))

theorem sixth (h : BinaryCode X) (ban : ¬ Enters tall X) (fit : X.nodes.length ≤ 6) :
    Enters X (path 5) ∨ Enters X (branch 0 0 3) ∨ Enters X (branch 0 1 2) ∨
    Enters X (branch 1 0 2) ∨ Enters X (branch 1 1 1) ∨ Enters X left ∨ Enters X right := by
  rcases tallCases h ban with p|⟨a,b,c,u,k,e⟩|⟨i,b,c,k,e⟩|⟨b,c,d,f,_,_,e⟩
  · exact .inl (pathCap p fit)
  · have le := (embSize e.1).trans fit
    rw [branchSize] at le
    right
    by_cases big : 3 ≤ c
    · exact .inl (compose e.2 (branchMono (by omega) (by omega) (by omega)))
    right
    by_cases zero : a = 0
    · exact .inl (compose e.2 (branchMono (by omega) (by omega) (by omega)))
    right
    by_cases small : b = 0
    · exact .inl (compose e.2 (branchMono (by omega) (by omega) (by omega)))
    exact .inr (.inl (compose e.2 (branchMono (by omega) (by omega) (by omega))))
  · have le := (embSize e.1).trans fit
    rw [sizePair,GreenStem.pathSize,branchSize] at le
    right; right; right; right; right
    by_cases short : c = 0
    · exact .inl (compose e.2 (monoPair (monoPath (by omega))
        (branchMono (d:=0) (e:=0) (f:=0) le_rfl (by omega) (by omega))))
    exact .inr (compose e.2 (monoPair (monoPath (b:=0) (by omega))
      (branchMono le_rfl (by omega) (by omega))))
  have le := (embSize e.1).trans fit
  rw [sizePair,branchSize,branchSize] at le
  omega

theorem afterDouble (ok : Run 4 (marker 3 1::double::xs)) :
    Run 6 xs ∧ ∀ X ∈ xs, Path X ∨ One X :=
  ⟨ok.2.2.2.2,fun X m => doubleCase (ok.2.1 X (.tail _ m)) (ok.2.2.2.1 X m)⟩

theorem afterLeft (ok : Run 4 (marker 3 1::tall::left::xs)) :
    Run 7 xs ∧ ∀ X ∈ xs, Path X ∨ Three X :=
  ⟨ok.2.2.2.2.2.2,fun X m => leftCase (ok.2.1 X (.tail _ (.tail _ m)))
    (ok.2.2.2.1 X (.tail _ m)) (ok.2.2.2.2.2.1 X m)⟩

theorem afterRight (ok : Run 4 (marker 3 1::tall::right::xs)) :
    Run 7 xs ∧ ∀ X ∈ xs, Path X ∨ WithLine X :=
  ⟨ok.2.2.2.2.2.2,fun X m => rightCase (ok.2.1 X (.tail _ (.tail _ m)))
    (ok.2.2.2.1 X (.tail _ m)) (ok.2.2.2.2.2.1 X m)⟩

#print axioms fifth
#print axioms sixth
#print axioms afterDouble
#print axioms afterLeft
#print axioms afterRight
end TreeThree.WeakTree
