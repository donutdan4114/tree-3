import TreeThree.MixedReplay
import TreeThree.MixedWarm
import TreeThree.StarDelay

/-! An initial segment avoids both mixed triples, in either order. -/
noncomputable section
namespace TreeThree.MixedDelay
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize up)
open FullCode (full)
open GuardPair (fork forkSize forkBig)
open ArmReplay (stem stemSize stemIn stemCancel)
open StarWarm (leaves)
open StarSpare (High)
open StarTypes (One Two Large low pad)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open MixOrder (Both)
variable {M N T U V W L T' U' V' W' : Tree 1} {x y p q : Trio}
  {j k : Nat} {c : Tree 1 → Tree 1}

local notation "A" => (bush leaves)
local notation "B" => (bush (leaves+1))
local notation "D" => (full leaves 2)
local notation "R" => (full leaves 6)

open GlobalExchange
open TrioNext (Opt)
variable {pre xs : List Trio}

def Arrangement (M N : Tree 1) :=
  (M = up A ∧ N = StarForms.Elong leaves) ∨ (M = StarForms.Elong leaves ∧ N = up A)

theorem delayed (cases : Arrangement M N) : PrefixReplay.Delayed ![M,M,N] := by
  obtain ⟨c,kit⟩ := make
  have fit := (MixedCases.fit cases).1
  have code : PrefixReplay.Code ![M,M,N] (Want M) (Image M c) := by
    refine ⟨fun _ u v => choose (MixedCases.choose cases u v),fun r => r.bound kit,
      fun r => r.eligible kit,?_,fun h r e => h.reflect kit fit r e⟩
    intro x p y r h j e
    exact r.avoid kit j (h.map e)
  exact code.early (MixedWarm.actual cases)

theorem early (cases : Arrangement M N)
    (opt : Opt Trio.initial Three (pre++x::xs))
    (k : pre.length < StarDelay.cut Trio.initial) : ¬ Match x ![M,M,N] :=
  delayed cases opt k

/-- Both mixed shapes must occur beyond the cut. -/
theorem forced (cases : Arrangement M N) (opt : Opt Trio.initial Three xs) :
    Profile.Present Match (xs.drop (StarDelay.cut Trio.initial)) ![M,M,N] := by
  obtain ⟨_,_,m⟩ := MixedCases.fit cases
  have swap : Arrangement N M := Or.symm cases |>.imp And.symm And.symm
  have n := (MixedCases.fit swap).2.2
  rw [bushSize] at m n
  apply (delayed cases).forced opt _ _ (TrioNext.law.refl _)
  · change M.n+M.n+N.n ≤ _
    rw [m,n]
    have e : leaves+1+1+(leaves+1+1)+(leaves+1+1) = Trio.initial+1 := by decide
    have := (StarDelay.room (by decide : 4 ≤ Trio.initial) le_rfl).1
    omega
  have l : 3 ≤ leaves := by decide
  intro j
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
  · change 3 ≤ M.n
    omega
  · change 3 ≤ M.n
    omega
  change 3 ≤ N.n
  omega

#print axioms room
#print axioms delayed
#print axioms early
#print axioms forced
end TreeThree.MixedDelay
end
