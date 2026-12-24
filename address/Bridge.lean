import Phi.WeakSpec
import TreeThree.WeakIndexed
import Mathlib.Data.List.NodupEquivFin

/-! Check the exact hypothesis used by Phyrion1343's linear upper bound.
The only external file imported is the pinned statement of the definitions. -/
noncomputable section
namespace TreeThree.Address
open Phi.Address
open FriedmanOrderBridge (Rooted IsInf)
open WeakIndexed (fits)
variable {l m : List Path}

def index (h : Valid l) : Fin l.length ≃ Point l := h.1.getEquiv l

def order (h : Valid l) : Rooted 1 where
  n := l.length
  colour := fun _ => 0
  anc := fun x y => Above (index h x).val (index h y).val
  refl := fun _ => List.prefix_rfl
  trans := fun a b => List.IsPrefix.trans a b
  anti := fun a b => (index h).injective
    (Subtype.ext (List.IsPrefix.eq_of_length_le a (List.IsPrefix.length_le b)))
  root := (index h).symm ⟨[],h.2.1⟩
  least := by
    intro x
    rw [Equiv.apply_symm_apply]
    exact ⟨_,List.nil_append _⟩
  linear := fun a b => List.prefix_or_prefix_of_prefix a b

theorem common (h : Valid l) (x y z : Fin l.length) :
    IsInf (order h) x y z ↔
      Common (index h z).val (index h x).val (index h y).val := by
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨a,b,?_⟩
    intro w u v
    have mem : w ∈ l := h.2.2 _ _ (index h x).property u
    obtain ⟨i,e⟩ := (index h).surjective ⟨w,mem⟩
    have ew : (index h i).val = w := congrArg Subtype.val e
    rw [←ew] at u v ⊢
    exact c i u v
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,fun i => c (index h i).val⟩

theorem copies (a : Valid l) (b : Valid m) (e : fits (order a) (order b)) : Copies l m := by
  obtain ⟨f,inj,_,inf⟩ := e
  refine ⟨fun x => index b (f ((index a).symm x)),fun _ _ h =>
    (index a).symm.injective (inj ((index b).injective h)),?_⟩
  intro w u v
  obtain ⟨i,rfl⟩ := (index a).surjective w
  obtain ⟨j,rfl⟩ := (index a).surjective u
  obtain ⟨k,rfl⟩ := (index a).surjective v
  simp only [Equiv.symm_apply_apply]
  exact fun h => (common b _ _ _).mp (inf _ _ _ ((common a j k i).mpr h))

theorem upper : Phi.Address.Upper 844424930131960 := by
  intro n L valid size bad
  apply WeakIndexed.three.2
  refine ⟨fun i => order (valid i),fun i => size i,?_⟩
  intro i j lt e
  exact bad i j lt (copies (valid i) (valid j) e)

#check upper
#print axioms upper
end TreeThree.Address
end
