import TreeThree.TerminalEighth

/-! A descending list of unary stems on a degree-four root pays the
remaining fixed deficit after trimming an expensive nonliteral pair. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open RayShape (child tipIn)
open StarWarm (graft arms noSmall)
open StrictSeeds (spike)
open Inside (m0)
open PairStart (Big row)
open ArmReplay (stem stemIn stemSize)
open UnaryWarm (cost3 bSize)
open QuadPhase (Trio Play Match cost)
variable {n s i j k : Nat} {A T G : Tree 1} {x y : Trio}

private theorem terminalGuard (G : Tree 1) : E G (graft 3 G) := by
  simpa [graft,arms] using child (arms 3 G) 0

private theorem terminalAvoid (hn : 5 ≤ n) (no : ¬ E (spike n) G) (i : Nat) :
    ¬ E (spike n) (stem (graft 3 G) i) := by
  induction i with
  | zero =>
    intro e
    obtain ⟨j,h⟩ := Inside.down (by omega : 4 < n+2) e
    have a : E (arms 3 G j) G := by
      cases j using Fin.cases with
      | zero => exact ProfileTrees.law.refl _
      | succ _ => exact tipIn _
    exact no (ProfileTrees.law.trans h a)
  | succ i ih =>
    exact fun e => ih (SecondLift.branchDive (by omega : 2 ≤ n+2) e)

private theorem terminalBig (hn : 5 ≤ n) (g : Big (n+1) G) (i : Nat) :
    Big (n+1) (stem (graft 3 G) i) := by
  have sub := ProfileTrees.law.trans (terminalGuard G) (stemIn _ i)
  refine ⟨⟨ProfileTrees.law.trans g.1.1 sub,?_⟩,g.2.trans_le (ProfileTrees.mono sub)⟩
  apply JointPack.avoidStem (by omega : 6 ≤ n+1)
  exact StarWarm.avoid (by omega : 3+1 < n+1+2) g.1.2

private theorem terminalMiss (p : TopImage n T G x y) :
    ¬ Match (row (n+1) T (stem (graft 3 G) i)) y := by
  obtain ⟨_,_,_,_,_,_,_,a,b,rfl⟩ := p
  intro e
  have h := ProfileTrees.law.trans (stemIn _ i) (upperCancel e)
  obtain ⟨j,k⟩ := Inside.down (by decide : 3 < 4) h
  rcases (by decide : ∀ z : Fin 3, z=0 ∨ z=1 ∨ z=2) j with rfl|rfl|rfl
  · exact noSmall (by rw [StarWarm.price]; omega : G.n < (graft 3 G).n) k
  · exact a (ProfileTrees.law.trans (terminalGuard G) k)
  exact b (ProfileTrees.law.trans (terminalGuard G) k)

private theorem terminalList (n : Nat) (T G : Tree 1)
    (fit : n+4 + T.n + G.n + 4 + k ≤ s) :
    Play s ((List.range k).reverse.map (fun i => row (n+1) T (stem (graft 3 G) i))) := by
  induction k generalizing s with
  | zero => trivial
  | succ k ih =>
    simp only [List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.map_cons]
    refine ⟨?_,?_,ih (by omega)⟩
    · rw [row,cost3,bSize,stemSize,StarWarm.price]
      omega
    intro y m e
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp m
    have lt := List.mem_range.mp (List.mem_reverse.mp h)
    have le := ProfileTrees.mono (upperCancel e)
    rw [stemSize,stemSize] at le
    omega

theorem terminalFill (hn : 5 ≤ n) (t : Big (n+1) T) (tf : Free n T)
    (miss : ¬ E A T) (g : Big (n+1) G) (no : ¬ E (spike n) G)
    (hit : E (m0 n) G) (fit : T.n+G.n ≤ s+3) (large : 20*(n+8) ≤ s) :
    ∃ fs, Play (2*s-4*(n+8)) fs ∧ 4*(n+8)+6 ≤ fs.length ∧
      ∀ x ∈ fs, TopTail n A T x ∧ (∃ V, x = row (n+1) T V ∧ Big (n+1) V) ∧
        ∀ u v, TopImage n T G u v → ¬ Match x v := by
  refine ⟨_,terminalList (k:=4*(n+8)+6) n T G (by omega),by simp,?_⟩
  intro x m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  have b := terminalBig hn g i
  have mark := ProfileTrees.law.trans hit
    (ProfileTrees.law.trans (terminalGuard G) (stemIn _ i))
  exact ⟨topTailFixed hn t tf miss b (terminalAvoid hn no i)
    (.inl (.inr (.inl mark))),⟨_,rfl,b⟩,fun _ _ p => terminalMiss p⟩

#print axioms terminalFill
end TreeThree.AfterSpike
end
