import TreeThree.FanNative

/-! A regular arm admits every child of the current forbidden tree.
At full degree the nonleaf count reduces the necessary number of such arms. -/
namespace TreeThree.FanCut
open NativeComb (Mono leaf leafAt compose)
open NativeBranches (Enters graft constructorLaw)
open scoped Classical

variable {d j m n : Nat}

theorem assignSubset {s t : Finset (Fin d)} (le : s.card ≤ t.card) :
    ∃ g : Equiv.Perm (Fin d), ∀ i ∈ s, g i ∈ t := by
  obtain ⟨r,sub,eq⟩ := Finset.exists_subset_card_eq le
  let u := Finset.equivOfCardEq (s:=s) (t:=r) eq.symm
  let v := Fintype.equivOfCardEq (α:={i // i ∉ s}) (β:={i // i ∉ r}) (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_coe,
      Fintype.card_coe,eq])
  refine ⟨Equiv.subtypeCongr u v,?_⟩
  intro i h
  apply sub
  convert (u ⟨i,h⟩).property using 1
  simp [Equiv.subtypeCongr,Equiv.sumCompl,h]

theorem noEdgeFits {T : Mono} (no : ¬ Enters edge T) (U : Mono) : Enters T U := by
  obtain ⟨m,f,h,l⟩ := splitMono T
  cases m with
  | zero =>
    have eq : f = Fin.elim0 := funext (fun i => i.elim0)
    subst f
    exact compose h (leafAt U)
  | succ m =>
    apply False.elim
    apply no
    apply compose _ l
    apply (constructorLaw ..).mpr
    exact .inl ⟨rfl,fun _ => 0,fun i k _ => Subsingleton.elim i k,fun i => leafAt _⟩

theorem regularSmall {p : Fin m → Mono} {f : Fin n → Mono}
    (hd : 7 ≤ d) (lt : m < d) (no : ¬ Enters (graft 0 p) (graft 0 f)) :
    (Finset.univ.filter (fun i => ∀ k, Enters (p k) (f i))).card ≤ d-2 := by
  by_contra bad
  let r := Finset.univ.filter (fun i => ∀ k, Enters (p k) (f i))
  have sz : m ≤ r.card := by unfold r; omega
  obtain ⟨s,sub,eq⟩ := Finset.exists_subset_card_eq sz
  apply no
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,s.orderEmbOfFin eq,fun _ _ e => (s.orderEmbOfFin eq).injective e,?_⟩
  intro k
  exact (Finset.mem_filter.mp (sub (s.orderEmbOfFin_mem eq k))).2 k

theorem nonleafBound {p : Fin d → Mono} (hj : 2 ≤ j) (le : j ≤ d)
    (low : Low d (j-1) (graft 0 p)) :
    (Finset.univ.filter (fun i => Enters edge (p i))).card ≤ j-1 := by
  by_contra bad
  let s := Finset.univ.filter (fun i : Fin d => i.val < j)
  let t := Finset.univ.filter (fun i => Enters edge (p i))
  have sz : s.card ≤ j := by
    let g : {i // i ∈ s} → Fin j := fun i => ⟨i.val.val,(Finset.mem_filter.mp i.property).2⟩
    have h := Fintype.card_le_of_injective g (by
      intro x y eq
      exact Subtype.ext (Fin.ext (congrArg (@Fin.val j) eq)))
    rwa [Fintype.card_coe,Fintype.card_fin] at h
  have mt : j ≤ t.card := by unfold t; omega
  obtain ⟨g,hit⟩ := assignSubset (sz.trans mt)
  have miss := low.2 (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at miss
  apply miss
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,g,fun _ _ e => g.injective e,?_⟩
  intro i
  by_cases lt : i.val < j
  · have hi := (Finset.mem_filter.mp (hit i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩))).2
    simpa [arms,lt] using hi
  · have nz : i.val ≠ 0 := by omega
    simpa [arms,nz,lt] using leafAt (p (g i))

theorem regularFull {p f : Fin d → Mono} (hj : 2 ≤ j) (le : j ≤ d)
    (low : Low d (j-1) (graft 0 p)) (no : ¬ Enters (graft 0 p) (graft 0 f)) :
    (Finset.univ.filter (fun i => ∀ k, Enters (p k) (f i))).card ≤ j-2 := by
  by_contra bad
  let r := Finset.univ.filter (fun i => ∀ k, Enters (p k) (f i))
  have sz : j-1 ≤ r.card := by unfold r; omega
  obtain ⟨g,hit⟩ := assignSubset ((nonleafBound hj le low).trans sz)
  apply no
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,g,fun _ _ e => g.injective e,?_⟩
  intro i
  by_cases h : Enters edge (p i)
  · exact (Finset.mem_filter.mp (hit i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).2 i
  · exact noEdgeFits h _

#print axioms assignSubset
#print axioms noEdgeFits
#print axioms regularSmall
#print axioms nonleafBound
#print axioms regularFull
end TreeThree.FanCut
