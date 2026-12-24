import TreeThree.PairStartBase
noncomputable section
namespace TreeThree.PairStart
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush bushSize up upIn upSize)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (Product top mid Later)
variable {k s r : Nat} {C D W T V : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}
open MiddleCut (Pairs bTop literal)
open MiddleSingle (Large Single Tall tall line)
open RayShape (chain chainSize)
open StarWarm (graft price reflect noLarger)

def warm (k : Nat) : List Trio :=
  [row k (aa k) (aa k),row k (up (aa k)) (ff k),row k (aa k) (ff k),row k (ff k) (ff k)]

theorem warmSpec (hk : 6 ≤ k) :
    Play (3*(k+3)+2) (warm k) ∧
      ∀ x ∈ warm k, Large k x ∧ ∀ T, Big k T → ¬ Match x (row k (dd k) T) := by
  obtain ⟨a,f,d⟩ := first hk
  obtain ⟨p,q,r,u⟩ := avoid hk
  obtain ⟨asize,fsize,_⟩ := small k
  have l : Big k (up (aa k)) :=
    ⟨JointWarm.Middle.raise hk a.1,by rw [upSize]; omega⟩
  have lt : ¬ E (up (aa k)) (aa k) := noSmall (by rw [upSize]; omega)
  have lf : ¬ E (up (aa k)) (ff k) := noSmall (by rw [upSize]; omega)
  constructor
  · unfold warm
    refine ⟨?_,?_,?_,?_,?_,?_,?_,by simp,trivial⟩
    · rw [row,cost3,bSize]; omega
    · intro x h e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact (compare hk l f e).elim (fun h => p h.2) (fun h => p h.1)
      · exact (compare hk a f e).elim (fun h => p h.2) (fun h => p h.1)
      exact (compare hk f f e).elim (fun h => p h.1) (fun h => p h.1)
    · rw [row,cost3,bSize,upSize]; omega
    · intro x h e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact (compare hk a f e).elim (fun h => lt h.1) (fun h => lf h.1)
      exact (compare hk f f e).elim (fun h => lf h.1) (fun h => lf h.1)
    · rw [row,cost3,bSize]; omega
    · intro x h e
      obtain rfl := List.mem_singleton.mp h
      exact (compare hk f f e).elim (fun h => p h.1) (fun h => p h.1)
    rw [row,cost3,bSize]; omega
  intro x h
  simp only [warm,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨ok hk a a,fun T t e => (compare hk d t e).elim (fun h => q h.1) (fun h => q h.2)⟩
  · exact ⟨ok hk l f,fun T t e => (compare hk d t e).elim (fun h => u h.1) (fun h => r h.2)⟩
  · exact ⟨ok hk a f,fun T t e => (compare hk d t e).elim (fun h => q h.1) (fun h => r h.2)⟩
  exact ⟨ok hk f f,fun T t e => (compare hk d t e).elim (fun h => r h.1) (fun h => r h.2)⟩

#print axioms warmSpec
end TreeThree.PairStart
end
