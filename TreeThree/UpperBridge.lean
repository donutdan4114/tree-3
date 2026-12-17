import TreeThree.UpperRaw
import TREEn

/-!
Translate three-colour meet trees to the expression with three unit
labels. A matching injects positions, so even isomorphic siblings are
assigned to distinct branches of the target.
-/
namespace TreeThree.Upper
open TreeResearch StandardTree NativeChildren

private def label (i : Fin 3) : Raw :=
  if i.val = 0 then .left .unit
  else if i.val = 1 then .right (.left .unit) else .right (.right .unit)

private theorem labelValid (i : Fin 3) :
    Valid (.sum .unit (.sum .unit .unit)) (label i) := by
  unfold label
  split
  · exact .left .unit
  split
  · exact .right (.left .unit)
  · exact .right (.right .unit)

private theorem labelFree (i : Fin 3) : cost (label i) = 0 := by
  unfold label
  split
  · simp [cost]
  split <;> simp [cost]

private theorem labelReflect {i j : Fin 3} (cmp : Emb (label i) (label j)) : i = j := by
  unfold label at cmp
  split_ifs at cmp <;> first | omega | simp only [Emb.right_iff, Emb.no_lr, Emb.no_rl] at cmp

private noncomputable def atPoint (p : Point 3) : Raw :=
  .node none (label (p.tree.colour p.root))
    ((branches p).map (fun i => atPoint (pointAt p i)))
termination_by mass p
decreasing_by exact smaller p _

private theorem validAt (p : Point 3) : Valid three (atPoint p) := by
  rw [atPoint]
  refine .node (.inl rfl) (labelValid _) ?_
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact validAt (pointAt p i)
termination_by mass p
decreasing_by exact smaller p _

private theorem sizeAt (p : Point 3) : cost (atPoint p) = mass p := by
  rw [atPoint,cost,labelFree,Nat.add_zero,List.map_map,NativeChildren.split p]
  congr 2
  apply List.map_congr_left
  intro i _
  exact sizeAt (pointAt p i)
termination_by mass p
decreasing_by exact smaller p _

/-- Recover a branch injection from a matching of the encoded lists.
No injectivity of the functions encoding the two lists is needed. -/
private theorem matchBranches {p r : Point 3} {a : Branch p → Raw} {b : Branch r → Raw}
    (h : Match Emb ((branches p).map a) ((branches r).map b)) :
    ∃ g : Branch p → Branch r, (∀ i j, g i = g j → i = j) ∧
      ∀ i, Emb (a i) (b (g i)) := by
  obtain ⟨f,inj,sub⟩ := h
  let pos (i : Branch p) : Fin ((branches p).map a).length :=
    (index p i).cast (List.length_map a).symm
  let dst (i : Branch p) : Fin (branches r).length :=
    (f (pos i)).cast (List.length_map b)
  refine ⟨fun i => (branches r).get (dst i),?_,?_⟩
  · intro i j eq
    have hit := getInj (branchesNodup r) eq
    have hitv := congrArg Fin.val hit
    have same := inj (pos i) (pos j) (Fin.ext hitv)
    have samev := congrArg Fin.val same
    have ij : index p i = index p j := Fin.ext samev
    exact (getIndex p i).symm.trans ((congrArg (branches p).get ij).trans (getIndex p j))
  · intro i
    have cmp := sub (pos i)
    simp only [List.get_eq_getElem,List.getElem_map] at cmp
    change Emb (a ((branches p).get (index p i))) (b ((branches r).get (dst i))) at cmp
    rwa [getIndex] at cmp

private theorem reflectAt (p r : Point 3) (h : Emb (atPoint p) (atPoint r)) : Below p r := by
  rw [atPoint,atPoint] at h
  rcases Emb.node_iff.mp h with ⟨_,col,sub⟩ | ⟨z,hz,dive⟩
  · obtain ⟨g,inj,hit⟩ := matchBranches sub
    exact glue (labelReflect col) g inj (fun i =>
      reflectAt (pointAt p i) (pointAt r (g i)) (hit i))
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    rw [←atPoint] at dive
    exact (nativeMatchOrDive ..).mpr (.inr ⟨j,reflectAt p (pointAt r j) dive⟩)
termination_by mass r
decreasing_by all_goals exact smaller r _

noncomputable def encode (T : Tree 3) : Raw :=
  atPoint ⟨T,NativeAddresses.root T⟩

theorem valid (T : Tree 3) : Valid three (encode T) :=
  validAt ⟨T,NativeAddresses.root T⟩

theorem size (T : Tree 3) : cost (encode T) = T.n :=
  (sizeAt _).trans (full T)

theorem reflect {S T : Tree 3} (h : Emb (encode S) (encode T)) : Nonempty (Embedding S T) := by
  obtain ⟨e⟩ := reflectAt ⟨S,NativeAddresses.root S⟩ ⟨T,NativeAddresses.root T⟩ h
  exact ⟨⟨e.f, fun {x y} eq => e.inj (NativeAddresses.above S x) (NativeAddresses.above S y) eq,
    fun x => e.colour (NativeAddresses.above S x),
    fun x y => e.inf (NativeAddresses.above S x) (NativeAddresses.above S y)⟩⟩

theorem encoded {k : Nat} {xs : List (Tree 3)} (h : TreeLegal k xs) :
    Legal Emb cost k (xs.map encode) ∧ ∀ x ∈ xs.map encode, Valid three x := by
  refine ⟨TreeResearch.transfer encode reflect (fun x => (size x).le) h,?_⟩
  intro x hx
  obtain ⟨T,_,rfl⟩ := List.mem_map.mp hx
  exact valid T

#print axioms encoded
end TreeThree.Upper
