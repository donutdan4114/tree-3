import TreeThree.JointBridge

/-! Five moves with a fixed pair of elongated arms from the second
move onward. After cancelling that pair, the last comparison fails
because the last upper arm has no upper star at depth two. -/
noncomputable section
namespace TreeThree.FiveRows
open TreeResearch
open ProfileTrees (E)
open RayShape (node tip tipIn up upIn upSize bush bushSize project)
open StarWarm (A B J noSmall)
open QuadPhase (Trio Play Match)
open TrioMore (Three)
open UnaryWarm (aSize bSize jSize cost3)
variable {k : Nat} {T U : Tree 1}

def side (k : Nat) := node ![B k,tip,tip]

def rows (k : Nat) : List Trio :=
  [![B k,B k,A k], ![J k,J k,J k], ![bush (k+3),J k,J k],
   ![up (up (B k)),J k,J k], ![side k,J k,J k]]

theorem sideSize (k : Nat) : (side k).n = k+6 := by
  simp [side,RayShape.total,Fin.sum_univ_succ,bSize]
  omega

private theorem small (k : Nat) (i : Fin 3) : E (![B k,tip,tip] i) (B k) := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact ProfileTrees.law.refl _
  · exact tipIn _
  exact tipIn _

private theorem dive {n : Nat} {f : Fin n → Tree 1} (h : 3 < n)
    (e : E (node f) (side k)) : E (node f) (B k) := by
  rcases project e with ⟨p,inj,_⟩|⟨i,a⟩
  · exact (not_le_of_gt h (NativeChildren.finiteInjection p (fun _ _ => @inj _ _))).elim
  exact ProfileTrees.law.trans a (small k i)

private theorem shallow (k : Nat) : ¬ E (up (up (B k))) (side k) := by
  have no : ¬ E (up (B k)) (B k) := noSmall (by rw [upSize]; omega)
  intro e
  rcases project e with ⟨p,_,a⟩|⟨i,a⟩
  · exact no (ProfileTrees.law.trans (a 0) (small k (p 0)))
  exact no (ProfileTrees.law.trans (upIn _) (ProfileTrees.law.trans a (small k i)))

private theorem first (hk : 6 ≤ k) : ¬ Match ![B k,B k,A k] ![T,J k,J k] := by
  rintro ⟨f,inj,h⟩
  have only {i : Fin 3} (e : E (B k) (![T,J k,J k] i)) : i = 0 := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · rfl
    · exact ((JointWarm.mid hk).2 e).elim
    exact ((JointWarm.mid hk).2 e).elim
  exact (by decide : (0 : Fin 3) ≠ 1) (inj ((only (h 0)).trans (only (h 1)).symm))

private theorem cancel (e : Match ![T,J k,J k] ![U,J k,J k]) : E T U := by
  have eq (V) : ![V,J k,J k] = TagTail.put ![J k,J k,J k] 0 V := by
    funext i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  rw [eq T,eq U] at e
  exact Second.putCancel e

theorem play (hk : 6 ≤ k) : Play (3*k+8) (rows k) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,trivial⟩
  · rw [cost3,bSize,aSize]; omega
  · intro y h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> exact first hk
  · rw [cost3,jSize]; omega
  · intro y h e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact (JointWarm.fresh hk).2.2 (cancel e)
    · exact ((JointWarm.above hk).raise hk).2.2 (cancel e)
    exact WordObstruction.starMiss (by omega : 3 ≤ k+1) (k+2)
      (dive (by omega : 3 < k+1) (cancel e))
  · rw [cost3,bushSize,jSize]; omega
  · intro y h e
    have no : ¬ E (bush (k+3)) (B k) := noSmall (by rw [bushSize,bSize]; omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · have b : 2 ≤ k+3 := by omega
      exact no (SecondLift.branchDive b (SecondLift.branchDive b (cancel e)))
    exact no (dive (by omega : 3 < k+3) (cancel e))
  · rw [cost3,upSize,upSize,bSize,jSize]; omega
  · intro y h e
    obtain rfl := List.mem_singleton.mp h
    exact shallow k (cancel e)
  · rw [cost3,sideSize,jSize]; omega
  · intro y h
    exact (List.not_mem_nil h).elim

theorem legal (hk : 6 ≤ k) : ∀ x ∈ rows k, Three x := by
  intro x h i
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
    simp [aSize,bSize,jSize,bushSize,upSize,sideSize] <;> omega

#print axioms play
#print axioms legal
end TreeThree.FiveRows
end
