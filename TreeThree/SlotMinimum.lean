import TreeThree.SlotReplay

/-! Once the three stars open the game, no subsequent move before the
cut can have an arm of the smaller star's shape. The other arms in the
target may have any sizes, subject only to the total allowance. -/
noncomputable section
namespace TreeThree.Slot
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize)
open StarWarm (leaves)
open QuadPhase (Trio Match cost)
open GuardPair (fork left right forkSize)
open TrioNext (Opt)
open PrefixReplay (Delayed)
open TrioMore (Three)
variable {U V : Tree 1} {x y : Trio} {xs pre : List Trio}

local notation "A" => (bush leaves)
local notation "B" => (bush (leaves+1))
local notation "t" => Trio.initial
local notation "r" => (StarDelay.cut Trio.initial)

private theorem marker (u : ¬ E B U) : ¬ E B (fork A U) := by
  intro h
  rcases RayShape.project h with ⟨p,inj,_⟩|⟨i,e⟩
  · have le : leaves+1 ≤ 2 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    exact (by decide : ¬ leaves+1 ≤ 2) le
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl|rfl
  · exact gap (leaves-1) e
  exact u e

private theorem minimumLeft (u : ¬ E B U) (size : (A).n+U.n+V.n ≤ t+r) :
    Delayed ![A,U,V] := by
  have pos := U.nonempty
  have spare := V.nonempty
  by_cases one : U.n = 1
  · -- The singleton leaves one vertex too little for the upper fork.
    have into : Match ![A,U,V] ![A,A,V] := MixOrder.vec (ProfileTrees.law.refl _)
      (ProfileTrees.law.trans (RayShape.one one) (RayShape.tipIn _)) (ProfileTrees.law.refl _)
    intro pre x xs opt early h
    exact StarDelay.early opt early (by omega : V.n ≤ t+r) (TrioNext.law.trans h into)
  have cs : (fork A U).n ≤ t+r := by rw [forkSize]; omega
  have fs : (fork B V).n ≤ t+r := by
    rw [bushSize] at size
    rw [forkSize,bushSize]
    omega
  have d := delayed (left A U) (marker u) (left B V) cs fs
  intro pre x xs opt early h
  exact d opt early (TrioNext.law.trans h
    (MixOrder.vec (ProfileTrees.law.refl _) (right _ _) (right _ _)))

theorem minimum (size : cost ![A,U,V] ≤ t+r)
    (avoid : ¬ Match StarChoice.candidate ![A,U,V]) : Delayed ![A,U,V] := by
  change (A).n+U.n+V.n ≤ t+r at size
  by_cases u : E B U
  swap
  · exact minimumLeft u size
  have v : ¬ E B V := by
    intro h
    apply avoid
    refine ⟨![1,2,0],by decide,?_⟩
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact u
    · exact h
    exact ProfileTrees.law.refl A
  have rev : Match ![A,U,V] ![A,V,U] := MixOrder.either (ProfileTrees.law.refl _)
    (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩)
  intro pre x xs opt early h
  exact minimumLeft (V:=U) v (by omega) opt early (TrioNext.law.trans h rev)

theorem minimumForced (size : cost ![A,U,V] ≤ t+r)
    (avoid : ¬ Match StarChoice.candidate ![A,U,V])
    (opt : Opt t Three xs) (ok : Three x) (into : Match x ![A,U,V]) :
    Profile.Present Match (xs.drop r) x := (minimum size avoid).forced opt size ok into

theorem noMinimum (opt : Opt t Three (pre++x::xs))
    (after : 0 < pre.length) (early : pre.length < r) (i : Fin 3)
    (a : E A (x i)) : ¬ E (x i) A := by
  intro b
  obtain ⟨U,V,g⟩ := MixOrder.orient x i
  have l : Match x ![A,U,V] := TrioNext.law.trans g.1
    (MixOrder.vec b (ProfileTrees.law.refl _) (ProfileTrees.law.refl _))
  have h : Match ![A,U,V] x := TrioNext.law.trans
    (MixOrder.vec a (ProfileTrees.law.refl _) (ProfileTrees.law.refl _)) g.2
  have size : cost ![A,U,V] ≤ t+r :=
    (TrioNext.mono h).trans (opt.suffix.1.1.trans (Nat.add_le_add_left early.le _))
  have avoid : ¬ Match StarChoice.candidate ![A,U,V] := by
    intro e
    cases pre with
    | nil => simp at after
    | cons z zs =>
      exact opt.1.2.1 x (List.mem_append_right _ List.mem_cons_self)
        (TrioNext.law.trans (StarOpening.first opt).1 (TrioNext.law.trans e h))
  exact minimum size avoid opt early l

#print axioms minimum
#print axioms minimumForced
#print axioms noMinimum
end TreeThree.Slot
end
