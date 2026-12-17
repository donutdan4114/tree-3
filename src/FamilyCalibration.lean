import FamilyArity
import OpeningEquivalence
import SortedFans

namespace FamilyCalibration
open TreeResearch
open ColourOpening (single)
open FamilyArity (image)

/-- At four colours, forbid the monochrome edge in each colour. The four source
singletons all survive. Their four one-colour images reflect colour equality. -/
noncomputable def cut (k : Fin 4) : Tree 4 :=
  OpeningEquivalence.labels (NativeBranches.real SortedFans.edgeTree) (fun _ => k)

private theorem alive (i k : Fin 4) : ¬Nonempty (Embedding (cut k) (single i)) := by
  rintro ⟨f⟩
  have h := NativeChildren.finiteInjection f.f (fun _ _ eq => f.inj eq)
  exact (by decide : ¬2≤1) h

theorem fourSingletons (i j : Fin 4) :
    Nonempty (Embedding (image 64 cut (single i)) (image 64 cut (single j))) ↔ i=j := by
  constructor
  · intro h
    have c := FamilyArity.nativeCompiler (J:=64) (by decide) (by decide) cut (fun _ _ => rfl)
      (fun _ => (by decide : 2≤64))
    have original := c.2.2 _ _ (alive i) (alive j) h
    obtain ⟨_,eq⟩ := (ColourOpening.hit i (single j)).mp original
    exact eq.symm
  · rintro rfl; exact ⟨⟨id,fun h => h,fun _ => rfl,fun _ _ => rfl⟩⟩

#print axioms fourSingletons
end FamilyCalibration
