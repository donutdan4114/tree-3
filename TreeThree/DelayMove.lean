import TreeThree.DelayBox

/-! At the first occurrence of a free arm, a later affordable high term
would pay for insertion of a one-vertex extension. The profile insertion
criterion handles all possible reorderings of the suffix at once. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (up upSize upIn)
open UnaryWarm (bSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open TrioNext (Opt Live)
variable {n s t : Nat} {A C : Tree 1} {x : Trio} {pre xs : List Trio}

theorem moveHigh (b : Gate n s A C) (o : Opt t (Remaining n) (pre ++ x::xs))
    (time : s = t+pre.length) (early : ∀ u ∈ pre, ¬ Reach n A u)
    (g : Both x (row (n+1) A C))
    (fit : ∀ y ∈ xs, High n A y → cost y ≤ s) :
    cost x = s ∧ ∀ y ∈ xs, ¬ High n A y := by
  classical
  have tail : Opt s (Live (Remaining n) pre) (x::xs) := time.symm ▸ o.suffix
  let z := row (n+1) A (up C)
  have hn := b.hn
  have arm : Big (n+1) (up C) :=
    ⟨JointWarm.Middle.raise (by omega) b.c.1,by have := b.c.2; rw [upSize]; omega⟩
  have live : Live (Remaining n) pre z := by
    refine ⟨freeRow hn b.a arm,?_⟩
    intro u m e
    exact early u m (entered hn b.a.1 arm (o.2.1 _ (List.mem_append_left _ m)) e)
  have price : cost z = cost x+1 := by
    unfold z
    rw [g.price,row,cost3,upSize]
    omega
  have sub : Match x z := TrioNext.law.trans g.1
    (MixOrder.vec (ProfileTrees.law.refl _) (ProfileTrees.law.refl _) (upIn _))
  have miss : ¬ Profile.Present Match (x::xs) z := by
    rintro ⟨y,m,e,_⟩
    rcases List.mem_cons.mp m with rfl|m
    · have := TrioNext.mono e
      omega
    exact tail.1.2.1 _ m (TrioNext.law.trans sub e)
  have block : Profile.Blocked Match cost (x::xs) s z := by
    by_contra no
    exact tail.maxed.2.2 z live ((Profile.insert TrioNext.law tail.maxed.1).mpr ⟨miss,no⟩)
  obtain ⟨j,_,gt,bound⟩ := block
  have le := tail.1.1
  have zero : j = 0 := by omega
  subst j
  refine ⟨by omega,?_⟩
  intro y m h
  have ready : Profile.Ready Match cost (x::xs) s y := by
    intro v q e
    rcases List.mem_cons.mp q with rfl|q
    · exact le
    exact fit v q (h.map hn e (tail.2.1 _ (.tail _ q)).1)
  have no : ¬ Match y z := fun e =>
    (entered hn b.a.1 arm (tail.2.1 _ (.tail _ m)).1 e).low hn b.a.2.1 h
  have pos : 0 < Profile.free Match cost (x::xs) s z :=
    List.countP_pos_iff.mpr ⟨y,.tail _ m,decide_eq_true ⟨ready,no⟩⟩
  exact Nat.not_le_of_lt pos bound

#print axioms moveHigh
end TreeThree.AfterSpike
end
