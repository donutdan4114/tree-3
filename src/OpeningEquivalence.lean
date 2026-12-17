import ColourOpening
import DeleteIndex

namespace OpeningEquivalence
open TreeResearch StandardTree GlobalExchange

def labels (T : Tree q) (f : V T → Fin k) : Tree k where
  n := T.n
  nonempty := T.nonempty
  colour := f
  meet := T.meet
  idem := T.idem
  comm := T.comm
  assoc := T.assoc
  ancestorsLinear := T.ancestorsLinear

def includeTree (c : Fin (q+1)) (T : Tree q) : Tree (q+1) :=
  labels T (fun x => DeleteIndex.skip c (T.colour x))

theorem includeOrder (c : Fin (q+1)) (S T : Tree q) :
    Nonempty (Embedding (includeTree c S) (includeTree c T)) ↔ Nonempty (Embedding S T) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨e.f,e.inj,fun x => DeleteIndex.skipInj c (e.label x),e.infimum⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨e.f,e.inj,fun x => congrArg (DeleteIndex.skip c) (e.label x),e.infimum⟩⟩

theorem image (c : Fin (q+1)) (T : Tree (q+1)) (absent : ∀ x, T.colour x≠c) :
    ∃ S, includeTree c S=T := by
  let S : Tree q := labels T (fun x => DeleteIndex.undo c (T.colour x) (absent x))
  refine ⟨S,?_⟩
  cases T with
  | mk n pos colour meet idem comm assoc anc =>
    have same : (fun x : Fin n => DeleteIndex.skip c (DeleteIndex.undo c (colour x) (absent x)))=colour :=
      funext (fun _ => DeleteIndex.back ..)
    change Tree.mk n pos _ meet idem comm assoc anc=_
    exact congrArg (fun lab => Tree.mk n pos lab meet idem comm assoc anc) same

theorem history (c : Fin (q+1)) (xs : List (Tree (q+1))) (t : Nat) :
    (TreeLegal t xs ∧ ∀ T∈xs, ∀ x, T.colour x≠c) ↔
    ∃ ys : List (Tree q), TreeLegal t ys ∧ ys.map (includeTree c)=xs := by
  constructor
  · rintro ⟨play,absent⟩
    induction xs generalizing t with
    | nil => exact ⟨[],trivial,rfl⟩
    | cons T xs ih =>
      obtain ⟨S,rfl⟩ := image c T (absent T (by simp))
      obtain ⟨ys,good,eq⟩ := ih (t+1) play.2.2 (fun U h => absent U (List.mem_cons_of_mem _ h))
      refine ⟨S::ys,⟨play.1,?_,good⟩,by simp [eq]⟩
      intro U hu cmp
      apply play.2.1 (includeTree c U) _ ((includeOrder c _ _).mpr cmp)
      rw [←eq]; exact List.mem_map_of_mem hu
  · rintro ⟨ys,play,rfl⟩
    refine ⟨TreeResearch.transfer (includeTree c) (fun cmp => (includeOrder c _ _).mp cmp)
      (fun _ => Nat.le_refl _) play,?_⟩
    intro T h x
    obtain ⟨S,_,rfl⟩ := List.mem_map.mp h
    exact DeleteIndex.miss c (S.colour x)

/-- Exact normalization of the entire remaining universe, for *every*
possible first colour; both histories have identical sizes and clocks. -/
theorem firstColour (c : Fin (q+1)) (xs : List (Tree (q+1))) :
    TreeLegal 1 (ColourOpening.single c::xs) ↔
    ∃ ys : List (Tree q), TreeLegal 2 ys ∧ ys.map (includeTree c)=xs := by
  rw [←history]
  constructor
  · intro h
    exact ⟨h.2.2,fun T hT x eq => h.2.1 T hT ((ColourOpening.hit _ _).mpr ⟨x,eq⟩)⟩
  · rintro ⟨play,absent⟩
    refine ⟨Nat.le_refl 1,?_,play⟩
    intro T ht cmp; obtain ⟨x,h⟩ := (ColourOpening.hit _ _).mp cmp
    exact absent T ht x h

theorem exactOpening (q : Nat) : TREE (q+1)=1+peak 2 (fun _ : Tree q => True) := by
  obtain ⟨⟨xs,play,eq⟩,upper⟩ := specification (q+1)
  obtain ⟨⟨ys,good,_,len⟩,cap⟩ := peakSpec 2 (fun _ : Tree q => True)
  apply Nat.le_antisymm
  · cases xs with
    | nil => simp at eq; omega
    | cons T xs =>
      obtain ⟨c,el⟩ := ColourOpening.opening play.1
      obtain ⟨absent,tail⟩ := (el xs).mp play
      obtain ⟨zs,legal,size⟩ := (history c xs 2).mp ⟨tail,absent⟩
      have ub := cap zs legal (fun _ _ => trivial)
      have equal := congrArg List.length size
      simp only [List.length_cons,List.length_map] at eq equal; omega
  · let c : Fin (q+1) := ⟨q,Nat.lt_succ_self q⟩
    have h := upper _ ((firstColour c _).mpr ⟨ys,good,rfl⟩)
    simp only [List.length_cons,List.length_map,len] at h; omega

#print axioms firstColour
#print axioms exactOpening
end OpeningEquivalence
