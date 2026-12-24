import TreeThree.JointBridge

/-! Replay each move twice in succession, allowing two extra vertices
from the outset. Only the first-to-second match must be excluded locally. -/
namespace TreeThree.DoubleStar
open QuadPhase (Trio Play Match cost)

theorem twice {I : Trio → Trio → Prop} {s t : Nat} {xs : List Trio}
    (back : ∀ {x p y q}, I x p → I y q → Match p q → Match x y)
    (ok : Play s xs)
    (has : ∀ x ∈ xs, ∃ p q, I x p ∧ I x q ∧ cost p ≤ cost x+2 ∧
      cost q ≤ cost x+2 ∧ ¬ Match p q) (fit : s+2 ≤ t) :
    ∃ ys, Play t ys ∧ ys.length = 2*xs.length ∧ ∀ p ∈ ys, ∃ x ∈ xs, I x p := by
  induction xs generalizing s t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨p,q,h,g,hp,hq,sep⟩ := has x List.mem_cons_self
    obtain ⟨ys,play,len,all⟩ := ih (t:=t+2) ok.2.2
      (fun z m => has z (List.mem_cons_of_mem _ m)) (by omega)
    have avoid {r} (u : I x r) : ∀ z ∈ ys, ¬ Match r z := by
      intro z m e
      obtain ⟨y,l,v⟩ := all z m
      exact ok.2.1 y l (back u v e)
    have bound := ok.1
    refine ⟨p::q::ys,⟨by omega,?_,by omega,avoid g,play⟩,?_,?_⟩
    · intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact sep
      exact avoid h z m
    · rw [List.length_cons,List.length_cons,List.length_cons,len]
      omega
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,h⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,g⟩
    obtain ⟨y,l,v⟩ := all z m
    exact ⟨y,List.mem_cons_of_mem _ l,v⟩

#print axioms twice
end TreeThree.DoubleStar
