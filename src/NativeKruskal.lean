import TreeOrder
import Kruskal

namespace StandardTree
open MinimalBad TreeResearch NativeWQO
structure Point (q : Nat) where
  tree : Tree q
  root : V tree
abbrev Branch (p : Point q) := {i : V p.tree // Child p.tree p.root i}
def pointAt (p : Point q) (i : Branch p) : Point q := ⟨p.tree,i.val⟩

structure MapBelow (p r : Point q) where
  f : V p.tree → V r.tree
  region : ∀ {x}, Anc p.tree p.root x → Anc r.tree r.root (f x)
  inj : ∀ {x y}, Anc p.tree p.root x → Anc p.tree p.root y → f x=f y → x=y
  colour : ∀ {x}, Anc p.tree p.root x → r.tree.colour (f x)=p.tree.colour x
  inf : ∀ {x y}, Anc p.tree p.root x → Anc p.tree p.root y →
      f (p.tree.meet x y)=r.tree.meet (f x) (f y)

abbrev Below (p r : Point q) := Nonempty (MapBelow p r)

private theorem rootOr {p : Point q} {x : V p.tree} (hx : Anc p.tree p.root x) :
    x=p.root ∨ ∃ i : Branch p, Anc p.tree i.val x := by
  by_cases e : x=p.root
  · exact Or.inl e
  · obtain ⟨i,hi,ix⟩ := branchExists hx (Ne.symm e); exact Or.inr ⟨⟨i,hi⟩,ix⟩

private theorem apart {p : Point q} (i : Branch p) {x : V p.tree} (h : Anc p.tree i.val x) :
    p.root≠x := fun eq => i.property.2.1 (anti i.property.1 (eq ▸ h))

/-- Glue arbitrary maps of child subtrees. The map of the parent roots is fixed,
but the individual child-root images may dive to any depth in their assigned branch. -/
theorem glue {p r : Point q} (lab : p.tree.colour p.root=r.tree.colour r.root)
    (g : Branch p → Branch r) (inj : ∀ i j, g i=g j → i=j)
    (childMap : ∀ i, Below (pointAt p i) (pointAt r (g i))) : Below p r := by
  classical
  let e (i : Branch p) := Classical.choice (childMap i)
  let run (i : Branch p) (x : V p.tree) : V r.tree := (e i).f x
  let chooseBranch (x : V p.tree) := ∃ i : Branch p, Anc p.tree i.val x
  let f (x : V p.tree) := if h : chooseBranch x then run h.choose x else r.root
  have atRoot : f p.root=r.root := by
    have none : ¬chooseBranch p.root := fun h => apart h.choose h.choose_spec rfl
    simp [f,none]
  have atChild (i : Branch p) {x : V p.tree} (ix : Anc p.tree i.val x) : f x=(e i).f x := by
    have yes : chooseBranch x := ⟨i,ix⟩
    have eq : yes.choose=i := Subtype.ext (uniqueBranch yes.choose.property i.property yes.choose_spec ix)
    simp only [f,dif_pos yes]
    exact congrArg (fun j => run j x) eq
  have region (i : Branch p) {x : V p.tree} (h : Anc p.tree i.val x) :
      Anc r.tree (g i).val (f x) := by rw [atChild i h]; exact (e i).region h
  refine ⟨⟨f,?_,?_,?_,?_⟩⟩
  · intro x hx
    rcases rootOr hx with eq | ⟨i,ix⟩
    · rw [eq,atRoot]; exact refl _
    · exact trans (g i).property.1 (region i ix)
  · intro x y hx hy eq
    rcases rootOr hx with ex | ⟨i,ix⟩
    · subst x
      rcases rootOr hy with ey | ⟨j,jy⟩
      · exact ey.symm
      · exact False.elim (apart (g j) (region j jy) (atRoot.symm.trans eq))
    · rcases rootOr hy with ey | ⟨j,jy⟩
      · subst y; exact False.elim (apart (g i) (region i ix) (atRoot.symm.trans eq.symm))
      · have ij := inj i j (Subtype.ext (uniqueBranch (g i).property (g j).property
          (region i ix) (eq.symm ▸ region j jy)))
        subst j
        rw [atChild i ix,atChild i jy] at eq
        exact (e i).inj ix jy eq
  · intro x hx
    rcases rootOr hx with eq | ⟨i,ix⟩
    · rw [eq,atRoot]; exact lab.symm
    · rw [atChild i ix]; exact (e i).colour ix
  · intro x y hx hy
    rcases rootOr hx with ex | ⟨i,ix⟩
    · subst x; change p.tree.meet p.root y=p.root at hy
      rw [hy,atRoot]
      rcases rootOr (p:=p) (x:=y) hy with ey|⟨j,jy⟩
      · rw [ey,atRoot,r.tree.idem]
      · exact (trans (g j).property.1 (region j jy)).symm
    · rcases rootOr hy with ey|⟨j,jy⟩
      · subst y; rw [p.tree.comm x p.root,hx,atRoot,r.tree.comm (f x) r.root]
        exact (trans (g i).property.1 (region i ix)).symm
      · by_cases eq : i=j
        · subst j; rw [atChild i (glb ix jy),atChild i ix,atChild i jy]
          exact (e i).inf ix jy
        · have src := splitMeet i.property j.property ix jy (fun h => eq (Subtype.ext h))
          have dst := splitMeet (g i).property (g j).property (region i ix) (region j jy)
            (fun h => eq (inj _ _ (Subtype.ext h)))
          rw [src,atRoot,dst]

noncomputable def branches (p : Point q) : List (Branch p) := by
  classical
  let candidates := (List.finRange p.tree.n).filter (fun i => decide (Child p.tree p.root i))
  exact candidates.attachWith _ (fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2)

theorem inBranches (p : Point q) (i : Branch p) : i∈branches p := by
  classical
  simp [branches,List.mem_attachWith,memAll,i.property]

noncomputable def children (p : Point q) : List (Point q) := (branches p).map (pointAt p)

private theorem samePoint {p : Point q} {i j : Branch p} (eq : pointAt p i=pointAt p j) :
    i=j := Subtype.ext (Fin.ext (congrArg (fun s : Point _ => s.root.val) eq))

theorem distinct (p : Point q) : (children p).Nodup := by
  classical
  unfold children
  apply List.Pairwise.map (R:=fun a b : Branch p => a≠b)
  · intro a b ne e; exact ne (samePoint e)
  unfold branches
  apply List.pairwise_iff_getElem.mpr
  intro i j ib jb lt eq
  have he := congrArg Subtype.val eq
  simp only [List.getElem_attachWith] at he
  have nd : (List.finRange p.tree.n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb lt eq
    have h := congrArg Fin.val eq
    simp [List.finRange] at h
    omega
  exact List.pairwise_iff_getElem.mp (List.Pairwise.filter _ nd) i j _ _ lt he

theorem nativeGood (q : Nat) : Good (@Below q) := by
  classical
  apply kruskal (fun p => p.tree.colour p.root) children (fun p => p.tree.n-depth p.tree p.root)
  · intro x y mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    have lt := depthStrict i.property.1 i.property.2.1
    have ub := depthBound i.val
    dsimp [pointAt]; omega
  · intro x y z ⟨e⟩ mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨⟨e.f,fun h => trans i.property.1 (e.region h),e.inj,e.colour,e.inf⟩⟩
  · intro x y lab sub
    obtain ⟨sel,inject,rel⟩ := select sub (distinct y)
    let obj (i : Branch x) : {z // z∈children x} :=
      ⟨pointAt x i,List.mem_map.mpr ⟨i,inBranches x i,rfl⟩⟩
    have origin (i : Branch x) := List.mem_map.mp (sel (obj i)).property
    let g (i : Branch x) := (origin i).choose
    have eqn (i : Branch x) : pointAt y (g i)=(sel (obj i)).val := (origin i).choose_spec.2
    apply glue lab g
    · intro i j eq
      have same := inject (obj i) (obj j) (Subtype.ext ((eqn i).symm.trans ((congrArg (pointAt y) eq).trans (eqn j))))
      exact samePoint (congrArg (fun t : {z // z∈children x} => t.val) same)
    · intro i; rw [eqn i]; exact rel (obj i)

/-- Unconditional labelled Kruskal for the original meet-table Tree and Embedding. -/
theorem friedmanKruskal (q : Nat) : Good (fun a b : Tree q => Nonempty (Embedding a b)) := by
  classical
  intro f bad
  let pt (i : Nat) : Point q := ⟨f i,(rootExists (f i)).choose⟩
  apply nativeGood q pt
  intro i j lt ⟨e⟩
  have all (k : Nat) (x : V (f k)) : Anc (f k) (pt k).root x := (rootExists _).choose_spec x
  apply bad i j lt
  exact ⟨⟨e.f,fun {x y} eq => e.inj (all i x) (all i y) eq,
            fun x => e.colour (all i x),fun x y => e.inf (all i x) (all i y)⟩⟩

#print axioms glue
#print axioms friedmanKruskal
end StandardTree
