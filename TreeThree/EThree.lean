import TreeThree.ESix
import TreeThree.ECopies
import TreeThree.EJ
import TreeThree.EJPrelude

/-! Compare J₁, J₂ and L₂ by playing a common 26-term prelude
followed by five copies of every move of the suffix. -/
namespace TreeThree.EThree
open TreeResearch GlobalExchange Small Opening OpeningHC OpeningFour
open NativeBranches (real)
open FriedmanOrderBridge (TREE)

def sorted := groupJ ++ [four .bent 1 1 1 0]
def threeLeft := groupK ++ [four .stem 1 1 0 1]

theorem discard {P : Bi} (p : P ∈ sorted) : 26 + 5 * residual P ≤ score hit D := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 5 (fun T => after hit E₀ T ∧ ¬ E P T)).1
  obtain ⟨ys,h,sz,src⟩ := ECopies.replay (k:=30) (c:=5) (extra:=5) real EJ.code ok all (by decide)
    (fun T ht d hd => by
      have a := EJ.size ht.1 d
      change (EJ.code d T).nodes.length ≤ _
      omega)
    (fun T _ d e lt _ => EJ.strict T lt)
    (fun _ hs _ ht _ _ _ _ => EJ.reflection p hs.1 ht.1 ht.2)
  have h' := EJPrelude.extend h (by
    intro Y m
    obtain ⟨T,k,d,hd,rfl⟩ := src Y m
    exact ⟨EJ.accepts (all T k).1 d,EJ.safe p (all T k).1 (all T k).2 d⟩)
  rw [sz,len] at h'
  exact h'

theorem partition {P : Bi} : P ∈ ESix.six ↔ P ∈ sorted ∨ P ∈ threeLeft := by
  simp only [ESix.six,sorted,threeLeft,groupL,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  tauto

theorem remaining :
    score hit E₀ ≤ score hit D ↔ ∀ P ∈ threeLeft, 1 + residual P ≤ score hit D := by
  rw [ESix.remaining]
  constructor
  · exact fun h P m => h P (partition.mpr (.inr m))
  · intro h P m
    rcases partition.mp m with c|s
    · have := discard c
      omega
    exact h P s

theorem oneOpening (h : ∀ P ∈ threeLeft, 1 + residual P ≤ score hit D) :
    TREE 3 = 3 + score OpeningLift.anyTree D ∧ TREEn.u 0 = 4 + score (Front.allow 0) D :=
  OpeningTwo.ifD (remaining.mpr h)

#print axioms discard
#print axioms remaining
end TreeThree.EThree
