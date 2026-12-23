import TreeThree.EJPreludeFrame

/-! A common 26-turn preliminary play for J₁ and J₂. The only
change to ResearchChains is at turn six. Use a unary ancestor
of the four-arm tree instead of lengthening a side branch. -/
namespace TreeThree.EJPrelude
open NativeBranches FundingShapes
open TreeResearch (TreeLegal)
open GlobalExchange Opening
open Small (hit)
open OpeningHC (D)

private def frames : List Frame :=
  [⟨false,4,0,0,0⟩, ⟨true,3,0,1,0⟩, ⟨false,3,2,1,0⟩] ++
  ([3,2,1].map fun r => ⟨false,3,1,r,0⟩) ++
  ([7,6,5,4,3,2,1].map fun r => ⟨false,3,0,r,0⟩) ++
  ((List.range 12).reverse.map fun k => ⟨false,3,3,0,k⟩)

private def check : Nat → List Frame → Bool
  | _,[] => true
  | k,s::ss =>
    decide s.Good && decide (s.tree.nodes.length ≤ k) &&
      ss.all (fun t => decide (¬ s.Le t)) && check (k+1) ss

private theorem sound {k : Nat} {ss : List Frame} (ok : check k ss = true) :
    TreeLegal k (ss.map fun s => real s.tree) ∧ ∀ s ∈ ss, s.Good := by
  induction ss generalizing k with
  | nil => exact ⟨trivial,by simp⟩
  | cons s ss ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨⟨⟨g,size⟩,bad⟩,tail⟩ := ok
    obtain ⟨legal,good⟩ := ih tail
    refine ⟨⟨size,?_,legal⟩,?_⟩
    · intro T h e
      obtain ⟨t,m,rfl⟩ := List.mem_map.mp h
      exact bad t m (compare g (good t m) ((NativeBranches.exact ..).mpr e))
    intro t h
    rcases List.mem_cons.mp h with rfl|h
    · exact g
    exact good _ h

noncomputable def front := real blocker :: frames.map fun s => real s.tree

theorem frontSize : front.length = 26 := rfl

private theorem blockerAfter : after hit D (real blocker) := by
  rw [← Patterns.realize_eq]
  refine ⟨(Small.marked_iff _).mp (by decide +kernel),?_,?_⟩
  · unfold Small.E
    rw [← Alphabet.fits_iff]
    decide +kernel
  · unfold Small.E
    rw [← Alphabet.fits_iff]
    decide +kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem certificate : check 5 frames = true := by decide +kernel

theorem ready : TreeLegal 4 front ∧ ∀ S ∈ front,
    after hit D S ∧ ∀ T, Safe T → ¬ Small.E S (real T) := by
  obtain ⟨legal,good⟩ := sound certificate
  refine ⟨⟨by exact Nat.le_refl 4,?_,legal⟩,?_⟩
  · intro T h e
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp h
    exact (valid (good s m)).2 ((NativeBranches.exact ..).mpr e)
  intro S h
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨blockerAfter,fun T ok e => ok.1 ((NativeBranches.exact ..).mpr e)⟩
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp h
  exact ⟨(valid (good s m)).1,fun T ok e => excluded (good s m) ok
    ((NativeBranches.exact ..).mpr e)⟩

theorem extend {ys : List Bi} (ok : TreeLegal 30 (ys.map real))
    (all : ∀ T ∈ ys, after hit D (real T) ∧ Safe T) : 26 + ys.length ≤ score hit D := by
  have tail : TreeLegal (4 + front.length) (ys.map real) := by rw [frontSize]; exact ok
  have legal := DecimalExchange.join ready.1 tail (by
    intro S hs T ht
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp ht
    exact (ready.2 S hs).2 _ (all _ m).2)
  have cap := (peakSpec 4 (after hit D)).2 _ legal (by
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · exact (ready.2 T h).1
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp h
    exact (all t m).1)
  rw [List.length_append,frontSize,List.length_map] at cap
  exact cap

#print axioms ready
#print axioms extend
end TreeThree.EJPrelude
