import TreeThree.ExtraReplay
import TreeThree.SixTests

/-! Every optimum selects the second of the three questions, far
beyond the opening. Both rows with an upper star and X drop out. -/
noncomputable section
namespace TreeThree.Extra
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize up)
open FullCode (full)
open StarWarm (leaves)
open TrioNext (Opt)
open TrioMore (Three)
open QuadPhase (Trio Match cost)
open StarDelay (cut)
variable {x y : Trio} {xs : List Trio}
local notation "A" => (bush leaves)
local notation "B" => (bush (leaves+1))
local notation "X" => (up A)
local notation "Y" => (StarForms.Elong leaves)
local notation "Q" => (full leaves 3)

set_option exponentiation.threshold 1000
private theorem size {d n : Nat} (hd : 0 < d) (f : StarTypes.Funded d 2 n) :
    cost (target d) ≤ n := by
  have h : 3*(bush (d+1)).n+3+(full d 6).n ≤ n := f.2
  have r : (full d 3).n ≤ (full d 6).n :=
    ProfileTrees.mono (FullCode.fullIn hd (by decide : 3 ≤ 6))
  change (bush (d+1)).n + (up (bush d)).n + (full d 3).n ≤ _
  rw [RayShape.upSize,bushSize,bushSize]
  rw [bushSize] at h
  omega

theorem affordable : cost (target leaves) ≤ Trio.initial + cut Trio.initial := by
  have h := size (by decide : 0 < leaves) StarTypes.actualFunds
  have b : 2^600 ≤ cut Trio.initial :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 600 ≤ 999*Trio.initial)
  exact h.trans (b.trans (Nat.le_add_left _ _))

theorem forced (opt : Opt Trio.initial Three xs) (ok : Three x)
    (into : Match x (target leaves)) :
    Profile.Present Match (xs.drop (cut Trio.initial)) x :=
  delayed.forced opt affordable ok into

theorem taller : E (up Y) Q := by
  have h := (MixedCases.fit (M:=X) (N:=Y) (.inl ⟨rfl,rfl⟩)).2.1
  exact RayShape.align (fun _ => ⟨0,(by decide : 0 < leaves)⟩)
    (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => h)

private theorem direct (a : E (x 0) B) (b : E (x 1) X) (c : E (x 2) Q) :
    Match x (target leaves) := by
  refine ⟨id,Function.injective_id,?_⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact a
  · exact b
  exact c

theorem question (opt : Opt Trio.initial Three xs) :
    Profile.Present Match (xs.drop (cut Trio.initial)) (SixTests.question 1) := by
  apply forced opt (SixTests.ready 1).1
  exact direct (ProfileTrees.law.refl B) (ProfileTrees.law.refl X) taller

theorem two (i : Fin 2) : Match (SixList.row (.inl (i.succ.castSucc))) (target leaves) := by
  obtain ⟨l,r,_⟩ := MixedCases.fit (M:=X) (N:=Y) (.inl ⟨rfl,rfl⟩)
  have h : E (full leaves 2) Q := FullCode.fullIn (by decide) (by decide)
  rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
  · exact direct (ProfileTrees.law.refl B) (ProfileTrees.law.refl X)
      (ProfileTrees.law.trans l h)
  exact direct (ProfileTrees.law.refl B) (ProfileTrees.law.refl X)
    (ProfileTrees.law.trans r h)

#print axioms affordable
#print axioms forced
#print axioms taller
#print axioms question
#print axioms two
end TreeThree.Extra
end
