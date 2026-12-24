import TreeThree.NineTime

/-! In a triple of pure green trees, choose a smallest arm avoiding
the green fork, whenever one exists. Add a unary green parent to
each other arm avoiding the fork. This costs at most two vertices. -/
namespace TreeThree.NineQuad
open NativeBranches FundingShapes EJ

variable {A X Y : Bi} {xs ys : Fin 3 → Bi} {i j : Fin 3}

def Straight (X : Bi) := ¬ Enters T5.forkTop X

theorem Straight.down (h : Straight Y) (e : Enters X Y) : Straight X :=
  fun a => h (into a e)

theorem Straight.up (h : Straight X) : Straight (unary C X) := by
  intro e
  obtain ⟨_,d⟩ := forcedDive _ _ _ _ (by decide : 1 < 2) e
  exact h d

private theorem noFork (c : ¬ Has X) (h : Straight X) :
    ¬ Small.E DGoal.F (real (unary B X)) := by
  intro e
  have u := (NativeBranches.exact ..).mpr (ProfileTrees.law.trans T5.chain.avoid e)
  rcases (constructorLaw ..).mp u with ⟨_,_,_,sub⟩|⟨_,d⟩
  · exact h (sub 0)
  exact c (into (hasRoot _) d)

theorem Straight.order (a : Straight X) (b : Straight Y) (c : ¬ Has X) (d : ¬ Has Y)
    (le : X.nodes.length ≤ Y.nodes.length) : Enters X Y :=
  PayloadOrder.reflect (.inl rfl) c d (noFork c a) (noFork d b) le

private theorem pick (xs : Fin 3 → Bi) :
    ∃ i, ∀ j, Straight (xs j) → Straight (xs i) ∧
      (xs i).nodes.length ≤ (xs j).nodes.length := by
  classical
  by_cases available : ∃ k, ∃ j, Straight (xs j) ∧ (xs j).nodes.length = k
  · obtain ⟨i,a,len⟩ := Nat.find_spec available
    exact ⟨i,fun j b => ⟨a,len.le.trans (Nat.find_min' available ⟨j,b,rfl⟩)⟩⟩
  exact ⟨0,fun j b => (available ⟨_,j,b,rfl⟩).elim⟩

noncomputable def least (xs : Fin 3 → Bi) : Fin 3 := (pick xs).choose

theorem leastInto (c : ∀ i, ¬ Has (xs i)) (h : Straight (xs i)) :
    Enters (xs (least xs)) (xs i) := by
  obtain ⟨a,le⟩ := (pick xs).choose_spec i h
  exact Straight.order a h (c _) (c _) le

open Classical in
noncomputable def triple (xs : Fin 3 → Bi) (i : Fin 3) : Bi :=
  if i ≠ least xs ∧ Straight (xs i) then unary C (xs i) else xs i

theorem tripleKeep (xs : Fin 3 → Bi) : triple xs (least xs) = xs (least xs) :=
  if_neg (fun h => h.1 rfl)

theorem tripleUp (xs : Fin 3 → Bi) (i : Fin 3) : Enters (xs i) (triple xs i) := by
  rw [triple]
  split
  · exact SevenArms.up _
  exact EChain.self _

theorem tripleClear (c : ∀ i, ¬ Has (xs i)) : ∀ i, ¬ Has (triple xs i) := by
  intro i
  rw [triple]
  split
  · intro e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨_,d⟩
    · contradiction
    exact c i d
  exact c i

theorem tripleSize (_c : ∀ i, ¬ Has (xs i)) :
    ((List.finRange 3).map fun i => (triple xs i).nodes.length).sum ≤
      ((List.finRange 3).map fun i => (xs i).nodes.length).sum + 2 := by
  have bound (i) : (triple xs i).nodes.length ≤ (xs i).nodes.length + 1 := by
    rw [triple]
    split
    · exact (T5.unarySize _).le
    exact Nat.le_succ _
  have a := bound 0
  have b := bound 1
  have d := bound 2
  have three : List.finRange 3 = [0,1,2] := by decide
  simp only [three,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  have cases : least xs = 0 ∨ least xs = 1 ∨ least xs = 2 := by omega
  have eq := tripleKeep xs
  rcases cases with h|h|h <;> rw [h] at eq <;> rw [eq] <;> omega

theorem tripleOne (_c : ∀ i, ¬ Has (xs i)) {A : Bi} (i : Fin 3)
    (e : Enters (unary C A) (triple xs i)) : Enters A (xs i) := by
  rw [triple] at e
  split at e
  · exact GreensOrder.cancelUnary e
  exact into (SevenArms.up _) e

private theorem keepLeaf (e : Enters (triple xs i) (leaf C)) : i = least xs := by
  have straight : Straight (xs i) := by
    intro d
    have bound := EChain.mono (into d (into (tripleUp xs i) e))
    exact absurd bound (by decide : ¬ 3 ≤ 1)
  by_contra ne
  rw [triple,if_pos ⟨ne,straight⟩] at e
  have len : (unary C (xs i)).nodes.length ≤ 1 := EChain.mono e
  rw [T5.unarySize] at len
  have pos := List.length_pos_of_mem (xs i).root
  omega

theorem tripleLeaf (_c : ∀ i, ¬ Has (xs i)) {i j : Fin 3}
    (a : Enters (triple xs i) (leaf C)) (b : Enters (triple xs j) (leaf C)) : i=j :=
  (keepLeaf a).trans (keepLeaf b).symm

#print axioms tripleClear
#print axioms tripleSize
#print axioms tripleOne
#print axioms tripleLeaf
end TreeThree.NineQuad
