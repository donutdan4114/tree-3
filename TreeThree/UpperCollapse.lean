import TreeThree.UpperGame
import NativeChildren
import OpeningEquivalence

/-!
At turn two, a singleton or edge forbids some ordered pair of colours
on any strict ancestor chain. Below the first occurrence of the ancestor
colour, every child subtree is then monochromatic with a fixed colour.
Store that forest in the label of a terminal, retaining one unit of cost
per original vertex, and reflect the comparison of the resulting codes.
-/
namespace TreeThree.Upper
open TreeResearch StandardTree NativeChildren

namespace Collapse

def Avoid (X Y : Fin 2) (T : Tree 2) : Prop :=
  ∀ u v, Anc T u v → u ≠ v → T.colour u = X → T.colour v ≠ Y

/-- A tree of size at most two can be placed on a suitably coloured
strict ancestor chain. When there is no second vertex, its colour
constraint is superfluous. -/
theorem forbidden (S : Tree 2) (small : S.n ≤ 2) :
    ∃ X Y, ∀ T, ¬Nonempty (Embedding S T) → Avoid X Y T := by
  let r := NativeAddresses.root S
  obtain ⟨s,other⟩ : ∃ s : V S, ∀ i : V S, i ≠ r → i = s := by
    by_cases h : ∃ i : V S, i ≠ r
    · obtain ⟨s,ne⟩ := h
      refine ⟨s,?_⟩
      intro i hi
      have rs : s.val ≠ r.val := fun e => ne (Fin.ext e)
      have ri : i.val ≠ r.val := fun e => hi (Fin.ext e)
      have h₁ := s.isLt
      have h₂ := r.isLt
      have h₃ := i.isLt
      apply Fin.ext
      omega
    · exact ⟨r,fun i hi => (h ⟨i,hi⟩).elim⟩
  refine ⟨S.colour r, S.colour s, ?_⟩
  intro T absent u v anc ne c d
  let f (i : V S) := if i = r then u else v
  have along (i : V S) : S.meet r i = r := NativeAddresses.above S i
  have back (i : V S) : S.meet i r = r := (S.comm i r).trans (along i)
  apply absent
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro i j eq
    by_cases hi : i = r <;> by_cases hj : j = r
    · exact hi.trans hj.symm
    · exact (ne (by simpa [f,hi,hj] using eq)).elim
    · exact (ne (by simpa [f,hi,hj] using eq.symm)).elim
    · exact (other i hi).trans (other j hj).symm
  · intro i
    by_cases hi : i = r
    · simpa [f,hi] using c
    · rw [show f i = v from if_neg hi, other i hi, d]
  · intro i j
    have uv : T.meet u v = u := anc
    by_cases hi : i = r <;> by_cases hj : j = r
    · subst i; subst j; rw [S.idem,T.idem]
    · subst i; rw [along]; simp [f,hj,uv]
    · subst j; rw [back,T.comm]; simp [f,hi,uv]
    · rw [other i hi,other j hj,S.idem,T.idem]

def Pure (Y : Fin 2) (p : Point 2) :=
  ∀ z, Anc p.tree p.root z → p.tree.colour z ≠ Y

theorem pureChild {X Y : Fin 2} {p : Point 2} (h : Avoid X Y p.tree)
    (mark : p.tree.colour p.root = X) (i : Branch p) : Pure Y (pointAt p i) := by
  intro z under
  have strict : p.root ≠ z := by
    intro eq
    have rev : Anc p.tree i.val p.root := eq.symm ▸ under
    exact i.property.2.1 (anti i.property.1 rev)
  exact h p.root z (trans i.property.1 under) strict mark

private theorem down {Y : Fin 2} {p : Point 2} (h : Pure Y p) (i : Branch p) :
    Pure Y (pointAt p i) :=
  fun z hz => h z (trans i.property.1 hz)

private theorem same {x y z : Fin 2} (hx : x ≠ z) (hy : y ≠ z) : x = y := by omega

/-- Recover a branch injection from a matching of the encoded lists.
No injectivity of the functions encoding the two lists is needed. -/
private theorem matchBranches {p r : Point 2} {a : Branch p → Raw} {b : Branch r → Raw}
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

/-- The unlabelled code for a monochrome subtree. -/
noncomputable def bare (p : Point 2) : Raw :=
  .node none .unit ((branches p).map (fun i => bare (pointAt p i)))
termination_by mass p
decreasing_by exact smaller p _

theorem bareValid (p : Point 2) : Valid U (bare p) := by
  rw [bare]
  refine .node (.inl rfl) .unit ?_
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact bareValid (pointAt p i)
termination_by mass p
decreasing_by exact smaller p _

theorem bareSize (p : Point 2) : cost (bare p) = mass p := by
  rw [bare,cost,cost,Nat.add_zero,List.map_map,NativeChildren.split p]
  congr 2
  apply List.map_congr_left
  intro i _
  exact bareSize (pointAt p i)
termination_by mass p
decreasing_by exact smaller p _

theorem bareReflect {Y : Fin 2} (p r : Point 2) (hp : Pure Y p) (hr : Pure Y r)
    (h : Emb (bare p) (bare r)) : Below p r := by
  rw [bare,bare] at h
  rcases Emb.node_iff.mp h with ⟨_,_,sub⟩ | ⟨z,hz,dive⟩
  · obtain ⟨g,inj,hit⟩ := matchBranches sub
    exact glue (same (hp _ (refl _)) (hr _ (refl _))) g inj (fun i =>
      bareReflect (pointAt p i) (pointAt r (g i)) (down hp i) (down hr (g i)) (hit i))
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    rw [←bare] at dive
    exact (nativeMatchOrDive ..).mpr (.inr ⟨j,bareReflect p (pointAt r j) hp (down hr j) dive⟩)
termination_by mass r
decreasing_by all_goals exact smaller r _

noncomputable def forest (p : Point 2) :=
  (branches p).map (fun i => bare (pointAt p i))

/-- Retain ordinary nodes and replace every first X by a bag terminal. -/
noncomputable def pack (X : Fin 2) (p : Point 2) : Raw :=
  if p.tree.colour p.root = X then .node (some 0) (.bag (forest p)) []
  else .node none .unit ((branches p).map (fun i => pack X (pointAt p i)))
termination_by mass p
decreasing_by exact smaller p _

theorem packValid (X : Fin 2) (p : Point 2) : Valid D (pack X p) := by
  rw [pack]
  split
  · refine .node (.inr rfl) (.bag ?_) (by simp)
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact bareValid (pointAt p i)
  · refine .node (.inl rfl) .unit ?_
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact packValid X (pointAt p i)
termination_by mass p
decreasing_by exact smaller p _

theorem packSize (X : Fin 2) (p : Point 2) : cost (pack X p) = mass p := by
  rw [pack]
  split
  · rw [cost,cost,forest,List.map_map,List.map_nil,List.sum_nil,Nat.add_zero,NativeChildren.split p]
    congr 2
    apply List.map_congr_left
    intro i _
    change max 1 (cost (bare (pointAt p i))) = _
    rw [bareSize,Nat.max_eq_right (positive _)]
  · rw [cost,cost,Nat.add_zero,List.map_map,NativeChildren.split p]
    congr 2
    apply List.map_congr_left
    intro i _
    exact packSize X (pointAt p i)
termination_by mass p
decreasing_by exact smaller p _

theorem packReflect {X Y : Fin 2} (p r : Point 2)
    (avoidP : Avoid X Y p.tree) (avoidR : Avoid X Y r.tree)
    (h : Emb (pack X p) (pack X r)) : Below p r := by
  rw [pack,pack] at h
  by_cases hp : p.tree.colour p.root = X
  · rw [if_pos hp] at h
    by_cases hr : r.tree.colour r.root = X
    · rw [if_pos hr] at h
      rcases Emb.node_iff.mp h with ⟨_,trees,_⟩|⟨z,hz,_⟩
      · obtain ⟨g,inj,sub⟩ := matchBranches (Emb.bag_iff.mp trees)
        exact glue (hp.trans hr.symm) g inj (fun i =>
          bareReflect (pointAt p i) (pointAt r (g i))
            (pureChild avoidP hp i) (pureChild avoidR hr (g i)) (sub i))
      · contradiction
    · rw [if_neg hr] at h
      rcases Emb.node_iff.mp h with ⟨bad,_,_⟩|⟨z,hz,dive⟩
      · contradiction
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
        apply (nativeMatchOrDive ..).mpr
        refine Or.inr ⟨j,packReflect p (pointAt r j) avoidP avoidR ?_⟩
        rwa [pack,if_pos hp]
  · rw [if_neg hp] at h
    by_cases hr : r.tree.colour r.root = X
    · rw [if_pos hr] at h
      rcases Emb.node_iff.mp h with ⟨bad,_,_⟩|⟨z,hz,_⟩ <;> contradiction
    · rw [if_neg hr] at h
      rcases Emb.node_iff.mp h with ⟨_,_,sub⟩|⟨z,hz,dive⟩
      · obtain ⟨g,inj,hit⟩ := matchBranches sub
        exact glue (same hp hr) g inj (fun i =>
          packReflect (pointAt p i) (pointAt r (g i)) avoidP avoidR (hit i))
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
        apply (nativeMatchOrDive ..).mpr
        refine Or.inr ⟨j,packReflect p (pointAt r j) avoidP avoidR ?_⟩
        rwa [pack,if_neg hp]
termination_by mass r
decreasing_by all_goals exact smaller r _

noncomputable def code (X : Fin 2) (T : Tree 2) : Raw :=
  pack X ⟨T,NativeAddresses.root T⟩

theorem size (X : Fin 2) (T : Tree 2) : cost (code X T) = T.n :=
  (packSize X _).trans (full T)

theorem reflect {X Y : Fin 2} {S T : Tree 2} (a : Avoid X Y S) (b : Avoid X Y T)
    (h : Emb (code X S) (code X T)) : Nonempty (Embedding S T) := by
  obtain ⟨e⟩ := packReflect ⟨S,NativeAddresses.root S⟩ ⟨T,NativeAddresses.root T⟩ a b h
  exact ⟨⟨e.f, fun {x y} eq => e.inj (NativeAddresses.above S x) (NativeAddresses.above S y) eq,
    fun x => e.colour (NativeAddresses.above S x),
    fun x y => e.inf (NativeAddresses.above S x) (NativeAddresses.above S y)⟩⟩

theorem sequence {X Y : Fin 2} {n : Nat} {xs : List (Tree 2)}
    (h : TreeLegal n xs) (good : ∀ T ∈ xs, Avoid X Y T) : Sequence D n xs.length := by
  refine ⟨xs.map (code X),?_,?_,List.length_map _⟩
  · induction xs generalizing n with
    | nil => trivial
    | cons S xs ih =>
      refine ⟨(size X S) ▸ h.1,?_,ih h.2.2 (fun _ mem => good _ (.tail _ mem))⟩
      intro y hy cmp
      obtain ⟨T,mem,rfl⟩ := List.mem_map.mp hy
      exact h.2.1 T mem (reflect (good S (.head _)) (good T (.tail _ mem)) cmp)
  · intro x hx
    obtain ⟨T,_,rfl⟩ := List.mem_map.mp hx
    exact packValid X ⟨T,NativeAddresses.root T⟩

end Collapse

theorem twoBridge (desc : Descent) {xs : List (Tree 2)} (h : TreeLegal 2 xs) :
    xs.length+2 ≤ B D 3 := by
  cases xs with
  | nil => exact Nat.le_trans (by decide : 2 ≤ 3) (B_base D 3)
  | cons S xs =>
    obtain ⟨X,Y,forbid⟩ := Collapse.forbidden S h.1
    have bound := cap desc (Collapse.sequence h.2.2 (fun T ht => forbid T (h.2.1 T ht)))
    change 3 + xs.length ≤ B D 3 at bound
    rw [List.length_cons]
    omega

theorem collapsed (desc : Descent) : StandardTree.TREE 3 + 1 ≤ ceiling := by
  obtain ⟨⟨xs,h,_,size⟩,_⟩ := GlobalExchange.peakSpec 2 (fun _ : Tree 2 => True)
  have cap := twoBridge desc h
  have start : StandardTree.TREE 3 = 1 + GlobalExchange.peak 2 (fun _ : Tree 2 => True) :=
    OpeningEquivalence.exactOpening 2
  unfold ceiling
  omega

#print axioms twoBridge
#print axioms collapsed
end TreeThree.Upper
