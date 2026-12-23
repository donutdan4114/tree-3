import TreeThree.OpeningADShape

/-! Convert a child of the original root to a centre. Its own colour
is encoded by a marker signature. All branches below it are green. -/
namespace TreeThree.OpeningAD
open StandardTree NativeChildren
open NativeComb (Mono)
open NativeBranches (Enters)
open NativeChartExtraction (listGraft)
open TreeResearch Opening OpeningMark Small

noncomputable def plain (p : Point 2) : Mono :=
  listGraft ((branches p).map (fun i => plain (pointAt p i)))
termination_by mass p
decreasing_by exact smaller p _

noncomputable def forest (p : Point 2) := (branches p).map (fun i => plain (pointAt p i))

theorem plainSize (p : Point 2) : (plain p).nodes.length = mass p := by
  rw [plain,NativeChartOrder.graftWeight,List.map_map,NativeChildren.split p]
  congr 2
  apply List.map_congr_left
  intro i _
  exact plainSize (pointAt p i)
termination_by mass p
decreasing_by exact smaller p _

theorem forestSize (p : Point 2) :
    1 + ((forest p).map (fun s => s.nodes.length)).sum = mass p := by
  rw [←plainSize p,plain,NativeChartOrder.graftWeight]
  rfl

theorem matchBranches {p r : Point 2} {α : Type} {R : α → α → Prop}
    {a : Branch p → α} {b : Branch r → α}
    (h : Matches R ((branches p).map a) ((branches r).map b)) :
    ∃ g : Branch p → Branch r, (∀ i j, g i = g j → i = j) ∧
      ∀ i, R (a i) (b (g i)) := by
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
    change R (a ((branches p).get (index p i))) (b ((branches r).get (dst i))) at cmp
    rwa [getIndex] at cmp

def Green (p : Point 2) := ∀ x, Anc p.tree p.root x → p.tree.colour x = 1
def Clean (p : Point 2) := ∀ i : Branch p, Green (pointAt p i)

theorem Green.clean {p : Point 2} (h : Green p) : Clean p :=
  fun i x ix => h x (StandardTree.trans i.property.1 ix)

theorem plainReflect (p r : Point 2) (hs : Green p) (ht : Green r)
    (cmp : Enters (plain p) (plain r)) : Below p r := by
  rw [plain,plain,listGraft,listGraft] at cmp
  rcases (NativeBranches.constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩ | ⟨i,dive⟩
  · obtain ⟨g,one,into⟩ := matchBranches (p:=p) (r:=r) (R:=Enters)
      (a:=fun i => plain (pointAt p i)) (b:=fun i => plain (pointAt r i)) ⟨f,inj,hit⟩
    exact glue ((hs _ (refl _)).trans (ht _ (refl _)).symm) g one
      (fun i => plainReflect _ _ (hs.clean i) (ht.clean _) (into i))
  · let j := (branches r).get (i.cast (List.length_map _))
    have sub : Enters (plain p) (plain (pointAt r j)) := by
      rw [plain,listGraft]
      simp only [List.get_eq_getElem,List.getElem_map] at dive
      exact dive
    exact (nativeMatchOrDive ..).mpr (.inr ⟨j,plainReflect p _ hs (ht.clean j) sub⟩)
termination_by mass r
decreasing_by all_goals exact smaller r _

theorem forestReflect {p r : Point 2} (hs : Clean p) (ht : Clean r)
    (lab : p.tree.colour p.root = r.tree.colour r.root)
    (cmp : Matches Enters (forest p) (forest r)) : Below p r := by
  obtain ⟨g,inj,hit⟩ := matchBranches cmp
  exact glue lab g inj (fun i => plainReflect _ _ (hs i) (ht _) (hit i))

noncomputable def original (S : Bi) : Point 2 := ⟨S,NativeAddresses.root S⟩

private theorem strict {T : Bi} {x y z : Small.V T} (h : Child T x y) (l : Anc T y z) :
    Above T x z :=
  ⟨StandardTree.trans h.1 l,fun e => h.2.1 (anti h.1 (e ▸ l))⟩

theorem singletonClean {S : Bi} (ok : after hit A S)
    (lab : (original S).tree.colour (original S).root = 0) : Clean (original S) := by
  intro i x hx
  apply (bit _).resolve_left
  intro blue
  exact ok.2.1 (edge_iff.mpr ⟨_,_,lab,blue,strict i.property hx⟩)

theorem mixedClean {S : Bi} (ok : after hit A S)
    (lab : (original S).tree.colour (original S).root = 1)
    (i : Branch (original S)) : Clean (pointAt (original S) i) := by
  intro j x hx
  apply (bit _).resolve_left
  intro blue
  have lower : Above S i.val x := strict j.property hx
  rcases bit (S.colour i.val) with zero|one
  · exact ok.2.1 (edge_iff.mpr ⟨_,_,zero,blue,lower⟩)
  exact ok.2.2 (path_iff.mpr ⟨_,_,_,lab,one,blue,⟨i.property.1,i.property.2.1⟩,lower⟩)

theorem originalReflect {S T : Bi} (cmp : Below (original S) (original T)) : E S T := by
  obtain ⟨e⟩ := cmp
  exact ⟨⟨e.f, fun {x y} eq => e.inj (NativeAddresses.above S x) (NativeAddresses.above S y) eq,
    fun x => e.colour (NativeAddresses.above S x),
    fun x y => e.inf (NativeAddresses.above S x) (NativeAddresses.above S y)⟩⟩

#print axioms plainReflect
#print axioms mixedClean
end TreeThree.OpeningAD
