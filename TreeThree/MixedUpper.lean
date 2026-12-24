import TreeThree.MixedRank

/-! Upper forks have to match each other, even after unary padding.
The two middle arms may still be permuted. -/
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

def upper (U V W : Tree 1) : Trio := ![U,V,fork B W]

theorem smallA : ¬ E B A := by
  intro h
  have e := ProfileTrees.mono h
  rw [bushSize,bushSize] at e
  omega

theorem atLast (u : ¬ E B U) (v : ¬ E B V) {i : Fin 3}
    (h : E B (pad (upper U V W) j i)) : i=2 := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact (u h).elim
  · exact (v h).elim
  rfl

theorem hasUpper (U V W j) : E B (pad (upper U V W) j 2) :=
  ProfileTrees.law.trans (GuardPair.left _ _) (stemIn _ _)

theorem onlyUpper (u : ¬ E B U) (v : ¬ E B V) (W j) :
    ¬ Two B (pad (upper U V W) j) := by
  rintro ⟨i,k,ne,h,g⟩
  exact ne ((atLast u v h).trans (atLast u v g).symm)

theorem upperHigh (u : E A U) (v : E A V) (W j) : High A (pad (upper U V W) j) := by
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact u
  · exact v
  exact ProfileTrees.law.trans (StarWarm.more (Nat.le_succ leaves)) (hasUpper U V W j)

theorem markFixed (hit : E M D) (V W j) : Mark M (pad (upper A (fork D V) W) j) :=
  ⟨2,1,by decide,hasUpper _ _ _ _,ProfileTrees.law.trans hit (GuardPair.left D V)⟩

theorem notMarked (u : ¬ E B U) (v : ¬ E B V) (a : ¬ E M U) (b : ¬ E M V)
    (W j) : ¬ Mark M (pad (upper U V W) j) := by
  rintro ⟨i,k,ne,h,g⟩
  have e := atLast u v h
  rcases (by decide : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2) k with rfl|rfl|rfl
  · exact a g
  · exact b g
  exact ne e

theorem wide (u : (A).n < U.n) (v : (A).n < V.n) (W j) :
    Large A (pad (upper U V W) j) := by
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact u
  · exact v
  exact (show (A).n < (B).n by rw [bushSize,bushSize]; omega).trans_le
    (ProfileTrees.mono (hasUpper _ _ _ _))

theorem tight (V W j) : ¬ Large A (pad (upper A (fork D V) W) j) :=
  fun h => Nat.lt_irrefl (A).n (h 0)

theorem upperCompare (u : ¬ E B U') (v : ¬ E B V')
    (h : Match (pad (upper U V W) j) (pad (upper U' V' W') k)) :
    E W W' ∧ ((E U U' ∧ E V V') ∨ (E U V' ∧ E V U')) := by
  obtain ⟨f,inj,s⟩ := h
  have e := s 2
  have h2 := atLast u v (ProfileTrees.law.trans (hasUpper U V W j) e)
  rw [h2] at e
  refine ⟨stemCancel e,?_⟩
  have i := inj.ne (by decide : (0:Fin 3) ≠ 1)
  have l := inj.ne (by decide : (0:Fin 3) ≠ 2)
  have w := inj.ne (by decide : (1:Fin 3) ≠ 2)
  have a := s 0
  have b := s 1
  rcases (by omega : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 1 ∧ f 1 = 0)) with ⟨p,q⟩|⟨p,q⟩
  · rw [p] at a
    rw [q] at b
    exact .inl ⟨a,b⟩
  rw [p] at a
  rw [q] at b
  exact .inr ⟨a,b⟩

theorem fixedCompare (v : ¬ E B V') (l : Both x ![A,V,W]) (r : Both y ![A,V',W'])
    (h : Match (pad (upper A (fork D V) W) j) (pad (upper A (fork D V') W') k)) :
    Match x y := by
  have m : ¬ E B (fork D V') := noUpper (FullCode.fullDegree _ _) v 0
  obtain ⟨w,o⟩ := upperCompare smallA m h
  rcases o with ⟨_,s⟩|⟨_,s⟩
  · exact l.wrap r (ProfileTrees.law.refl _) (.inl ⟨GuardPair.cancel s,w⟩)
  exact (not_le_of_gt largeD (ProfileTrees.mono (ProfileTrees.law.trans (GuardPair.left _ _) s))).elim

theorem freeCompare (u : ¬ E B U') (v : ¬ E B V') (l : Both x ![U,V,W]) (r : Both y ![U',V',W'])
    (h : Match (pad (upper U V W) j) (pad (upper U' V' W') k)) : Match x y := by
  obtain ⟨w,o⟩ := upperCompare u v h
  apply TrioNext.law.trans l.1
  apply TrioNext.law.trans _ r.2
  rcases o with ⟨a,b⟩|⟨a,b⟩
  · exact MixOrder.vec a b w
  refine ⟨![1,0,2],by decide,?_⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact a
  · exact b
  exact w

#print axioms upperCompare
#print axioms fixedCompare
#print axioms freeCompare
end TreeThree.MixedDelay
end
