import NativeAddresses

namespace NativeChildren
open StandardTree TreeResearch

theorem finiteInjection {m n : Nat} (f : Fin m → Fin n) (inj : ∀ i j, f i=f j → i=j) : m≤n := by
  apply Nat.le_of_not_gt; intro bad
  let v (i : Nat) := if ok : i<m then (f ⟨i,ok⟩).val else 0
  obtain ⟨i,j,lt,b,eq⟩ := MinimalBad.pigeon n v (fun i h => by
    have le : i<m := by omega
    simpa only [v,dif_pos le] using (f ⟨i,le⟩).isLt)
  have hi : i<m := by omega
  have hj : j<m := by omega
  simp only [v,dif_pos hi,dif_pos hj] at eq
  exact Nat.ne_of_lt lt (congrArg Fin.val (inj _ _ (Fin.ext eq)))

theorem getInj {xs : List α} (nd : xs.Nodup) {i j : Fin xs.length} (eq : xs.get i=xs.get j) : i=j := by
  apply Fin.ext
  apply List.getElem?_inj i.isLt nd
  rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
  exact congrArg some eq

theorem count {xs ys : List α} (unique : xs.Nodup) (into : ∀ x∈xs, x∈ys) : xs.length≤ys.length := by
  classical
  have seek (i : Fin xs.length) := List.get_of_mem (into _ (xs.get_mem i))
  let f (i : Fin xs.length) := (seek i).choose
  have val (i) : ys.get (f i)=xs.get i := (seek i).choose_spec
  exact finiteInjection f (fun i j eq => getInj unique ((val i).symm.trans ((congrArg ys.get eq).trans (val j))))

theorem branchesNodup (p : Point q) : (branches p).Nodup :=
  List.Pairwise.of_map (pointAt p) (fun _ _ h e => h (congrArg (pointAt p) e)) (distinct p)

noncomputable def index (p : Point q) (i : Branch p) := (List.get_of_mem (inBranches p i)).choose
theorem getIndex (p : Point q) (i : Branch p) : (branches p).get (index p i)=i :=
  (List.get_of_mem (inBranches p i)).choose_spec

noncomputable def vertices (p : Point q) : List (V p.tree) := by
  classical exact (List.finRange p.tree.n).filter (fun x => decide (Anc p.tree p.root x))
noncomputable def mass (p : Point q) := (vertices p).length

theorem sits (p : Point q) (x : V p.tree) : x∈vertices p ↔ Anc p.tree p.root x := by
  classical simp [vertices,memAll]

theorem finNodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr; intro i j hi hj lt eq
  simp [List.finRange] at eq; omega

theorem verticesNodup (p : Point q) : (vertices p).Nodup :=
  List.Pairwise.filter _ (finNodup _)

theorem positive (p : Point q) : 0<mass p := List.length_pos_of_mem ((sits p _).mpr (refl _))

theorem split (p : Point q) : mass p=1+((branches p).map (fun i => mass (pointAt p i))).sum := by
  let sub (i : Branch p) := vertices (pointAt p i)
  let all := p.root::(branches p).flatMap sub
  have allMem (x : V p.tree) : x∈all ↔ x∈vertices p := by
    rw [sits]
    constructor
    · rintro h
      rcases List.mem_cons.mp h with rfl|m
      · exact refl _
      · obtain ⟨i,_,under⟩ := List.mem_flatMap.mp m
        exact trans i.property.1 ((sits (pointAt p i) x).mp under)
    · intro hx
      by_cases eq : x=p.root
      · exact List.mem_cons.mpr (Or.inl eq)
      · obtain ⟨v,c,ix⟩ := branchExists hx (Ne.symm eq)
        let i : Branch p := ⟨v,c⟩
        exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨i,inBranches p i,(sits (pointAt p i) x).mpr ix⟩))
  have unique : all.Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨i,_,ix⟩ := List.mem_flatMap.mp h
      exact i.property.2.1 (anti i.property.1 ((sits (pointAt p i) p.root).mp ix))
    · apply List.pairwise_flatMap.mpr
      refine ⟨fun i _ => verticesNodup (pointAt p i),(branchesNodup p).imp ?_⟩
      intro i j ne x hx y hy eq
      subst y
      exact ne (Subtype.ext (uniqueBranch i.property j.property ((sits (pointAt p i) x).mp hx)
        ((sits (pointAt p j) x).mp hy)))
  have length := Nat.le_antisymm (count (verticesNodup p) (fun x hx => (allMem x).mpr hx))
    (count unique (fun x hx => (allMem x).mp hx))
  simpa only [mass,all,sub,List.length_cons,List.length_flatMap,Nat.add_comm _ 1] using length

theorem memberBound {k : Nat} {xs : List Nat} (h : k∈xs) : k≤xs.sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl|mem
    · simp
    · have := ih mem; simp; omega

theorem smaller (p : Point q) (i : Branch p) : mass (pointAt p i)<mass p := by
  rw [split p]
  have h := memberBound (List.mem_map.mpr ⟨i,inBranches p i,rfl⟩ :
    mass (pointAt p i)∈(branches p).map (fun k => mass (pointAt p k)))
  omega

theorem full (T : Tree q) : mass ⟨T,NativeAddresses.root T⟩=T.n := by
  classical
  have h : vertices ⟨T,NativeAddresses.root T⟩=List.finRange T.n := by
    apply List.filter_eq_self.mpr
    intro x _; exact decide_eq_true (NativeAddresses.above T x)
  simp [mass,h]

theorem atMost (p : Point q) : (branches p).length<mass p := by
  rw [split]
  have lower (xs : List (Branch p)) : xs.length≤(xs.map (fun i => mass (pointAt p i))).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => have h := positive (pointAt p x); simp only [List.length_cons,List.map_cons,List.sum_cons]; omega
  have := lower (branches p); omega

#print axioms split
#print axioms full
end NativeChildren
