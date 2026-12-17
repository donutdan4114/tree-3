import NativeKruskal
namespace StandardTree
open TreeResearch

theorem mapsAnc {p r : Point q} (e : MapBelow p r) {x y : V p.tree}
    (rx : Anc p.tree p.root x) (xy : Anc p.tree x y) : Anc r.tree (e.f x) (e.f y) := by
  unfold Anc
  rw [←e.inf rx (trans rx xy),xy]

def Restriction {p r : Point q} (e : MapBelow p r) (i : Branch p) (j : Branch r)
    (h : Anc r.tree j.val (e.f i.val)) : MapBelow (pointAt p i) (pointAt r j) where
  f := e.f
  region ix := trans h (mapsAnc e i.property.1 ix)
  inj hx hy := e.inj (trans i.property.1 hx) (trans i.property.1 hy)
  colour hx := e.colour (trans i.property.1 hx)
  inf hx hy := e.inf (trans i.property.1 hx) (trans i.property.1 hy)

def Align (p r : Point q) := p.tree.colour p.root=r.tree.colour r.root ∧
  ∃ g : Branch p → Branch r, (∀ i j, g i=g j → i=j) ∧
    ∀ i, Below (pointAt p i) (pointAt r (g i))

theorem nativeMatchOrDive (p r : Point q) :
    Below p r ↔ Align p r ∨ ∃ j : Branch r, Below p (pointAt r j) := by
  classical
  constructor
  · rintro ⟨e⟩
    by_cases root : e.f p.root=r.root
    · left
      have image (i : Branch p) : ∃ j : Branch r, Anc r.tree j.val (e.f i.val) := by
        have strict : r.root≠e.f i.val := fun eq => i.property.2.1
          (e.inj (refl _) i.property.1 (root.trans eq))
        obtain ⟨j,hj,le⟩ := branchExists (e.region i.property.1) strict
        exact ⟨⟨j,hj⟩,le⟩
      let g (i : Branch p) := (image i).choose
      have sits (i : Branch p) : Anc r.tree (g i).val (e.f i.val) := (image i).choose_spec
      refine ⟨by simpa [root] using (e.colour (refl _)).symm,g,?_,
        fun i => ⟨Restriction e i (g i) (sits i)⟩⟩
      intro i j eq
      apply Classical.byContradiction; intro ne
      have meet := e.inf i.property.1 j.property.1
      rw [splitMeet i.property j.property (refl i.val) (refl j.val) (fun h => ne (Subtype.ext h)),root] at meet
      have under := glb (sits i) (show Anc r.tree (g i).val (e.f j.val) by rw [eq]; exact sits j)
      rw [←meet] at under
      exact (g i).property.2.1 (anti (g i).property.1 under)
    · obtain ⟨j,c,le⟩ := branchExists (e.region (refl _)) (Ne.symm root)
      exact Or.inr ⟨⟨j,c⟩,⟨⟨e.f,fun {x} h => trans le (mapsAnc e (refl _) h),e.inj,e.colour,e.inf⟩⟩⟩
  · intro ans
    rcases ans with ⟨lab,g,inj,maps⟩|⟨j,⟨e⟩⟩
    · exact glue lab g inj maps
    · exact ⟨⟨e.f,fun h => trans j.property.1 (e.region h),e.inj,e.colour,e.inf⟩⟩

#print axioms nativeMatchOrDive
end StandardTree
