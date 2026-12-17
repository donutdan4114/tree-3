import ChartBranches

/-! Every monochrome native descendant region has a definite chart. Chart
reconstruction and the original region embed in each other. -/
namespace NativeChartExtraction
open StandardTree NativeChildren BinarySpine NativeCharts ChartBranches
open NativeGraft (comp identity)
open NativeBranches (real graft)
open NativeComb (Mono leaf)
open BinaryNative (top)
open SortedFans (edgeTree)

theorem massMono {s t : Point q} (h : Below s t) : mass s≤mass t := by
  classical
  obtain ⟨f⟩ := h
  let source (i : Fin (mass s)) := (vertices s).get i
  have below (i) : Anc s.tree s.root (source i) := (sits _ _).mp ((vertices s).get_mem i)
  have exists_ (i) := List.get_of_mem ((sits t _).mpr (f.region (below i)))
  let target (i : Fin (mass s)) := (exists_ i).choose
  have get (i) : (vertices t).get (target i)=f.f (source i) := (exists_ i).choose_spec
  exact finiteInjection target (fun i j e => getInj (verticesNodup _) (f.inj (below i) (below j)
    ((get i).symm.trans ((congrArg (vertices t).get e).trans (get j)))))

def Iso (p t : TreePoint) := Below p t ∧ Below t p
theorem isoMass {p t : TreePoint} (h : Iso p t) : mass p=mass t := Nat.le_antisymm (massMono h.1) (massMono h.2)

def listGraft (ks : List Mono) := graft 0 ks.get

theorem graftIso (p : TreePoint) (ds : List (Branch p)) (ks : List Mono)
    (same : ks.length=ds.length) (nd : ds.Nodup) (all : ∀i, i∈ds)
    (each : ∀i : Fin ks.length, Iso (pointAt p (ds.get (i.cast same))) (top (real (ks.get i)))) :
    Iso p (top (real (listGraft ks))) := by
  let ix (i : Branch p) : Fin ks.length := (List.get_of_mem (all i)).choose.cast same.symm
  have sect (i : Branch p) : ds.get ((ix i).cast same)=i := (List.get_of_mem (all i)).choose_spec
  constructor
  · apply glue (Subsingleton.elim _ _) (fun i => NativeGraft.child 0 ks.get (ix i))
    · intro i j eq; have u := NativeGraft.childInj 0 ks.get eq
      exact (sect i).symm.trans ((congrArg (fun k : Fin ks.length => ds.get (k.cast same)) u).trans (sect j))
    · intro i; have a := (each (ix i)).1; rw [sect] at a
      exact comp a (NativeGraft.childMaps 0 ks.get (ix i)).1
  · apply NativeGraft.assign (Subsingleton.elim _ _) (fun i => ds.get (i.cast same))
    · intro i j eq; exact Fin.ext (congrArg (fun k : Fin ds.length => k.val) (getInj nd eq))
    · exact fun i => (each i).2

theorem unaryList (a : Mono) : listGraft [a]=MarkerRank.unary a := by
  unfold listGraft MarkerRank.unary
  congr 1
  funext i
  change Fin 1 at i
  have h : i=(0 : Fin 1) := Subsingleton.elim _ _
  subst i; rfl

theorem unaryIso (p : TreePoint) {j : Branch p} (only : branches p=[j]) {a : Mono}
    (ch : Iso (pointAt p j) (top (real a))) : Iso p (top (real (MarkerRank.unary a))) := by
  rw [←unaryList]
  apply graftIso p [j] [a] rfl (by simp) (fun i => only ▸ inBranches p i)
  intro i; change Fin 1 at i; have e : i=(0 : Fin 1) := Subsingleton.elim _ _
  subst i; exact ch

theorem leafIso (p : TreePoint) (size : mass p=1) : Iso p (top (real leaf)) := by
  have a := atMost p; exact ⟨leafOut p (by omega),leafIn p⟩

theorem edgeIso (p : TreePoint) (size : mass p=2) : Iso p (top (real edgeTree)) := by
  have b := atMost p; have s := NativeChildren.split p
  cases h : branches p with
  | nil => simp [h] at s; omega
  | cons j r =>
    have emp : r=[] := by apply List.length_eq_zero_iff.mp; simp [h] at b; omega
    subst r
    apply unaryIso p h
    apply leafIso
    simp [h] at s; omega

noncomputable def small (p : TreePoint) (n : Nat) :=
  (branches p).filter (fun i => decide (mass (pointAt p i)=n))
theorem smallMem (p : TreePoint) (n : Nat) (i : Branch p) : i∈small p n ↔ mass (pointAt p i)=n := by
  simp [small,inBranches]

noncomputable def ordered (p : TreePoint) := small p 1 ++ small p 2 ++ exceptional p
theorem orderAll (p : TreePoint) (i : Branch p) : i∈ordered p := by
  have h := positive (pointAt p i)
  simp [ordered,smallMem,exceptionalMem]; omega

theorem orderNodup (p : TreePoint) : (ordered p).Nodup := by
  unfold ordered List.Nodup
  rw [List.pairwise_append,List.pairwise_append]
  have n1 : (small p 1).Nodup := (branchesNodup p).filter _
  have n2 : (small p 2).Nodup := (branchesNodup p).filter _
  have n3 : (exceptional p).Nodup := (branchesNodup p).filter _
  refine ⟨⟨n1,n2,?_⟩,n3,?_⟩
  · intro i hi j hj eq; subst j
    have a := (smallMem _ _ _).mp hi; have b := (smallMem _ _ _).mp hj; omega
  · intro i hi j hj eq; subst j
    have c := (exceptionalMem _ _).mp hj
    rcases List.mem_append.mp hi with a|b
    · have := (smallMem _ _ _).mp a; omega
    · have := (smallMem _ _ _).mp b; omega

theorem orderLen (p : TreePoint) : (small p 1).length+(small p 2).length+(exceptional p).length=(branches p).length := by
  have a := count (orderNodup p) (fun i _ => inBranches p i)
  have b := count (branchesNodup p) (fun i _ => orderAll p i)
  simpa [ordered,Nat.add_assoc] using Nat.le_antisymm a b

noncomputable def describe (p : TreePoint) : Form :=
  match branches p with
  | [j] => raise (describe (pointAt p j))
  | _ => .node 0 (small p 1).length (small p 2).length ((exceptional p).map (fun i => describe (pointAt p i)))
termination_by mass p
decreasing_by all_goals apply smaller

private theorem repeatMap {xs : List α} {f : α→β} {z : β} (h : ∀x∈xs, f x=z) :
    xs.map f=List.replicate xs.length z := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,h x (by simp),ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]
    rfl

private noncomputable def repr (p : TreePoint) (i : Branch p) : Mono :=
  if mass (pointAt p i)=1 then leaf else if mass (pointAt p i)=2 then edgeTree else build (describe (pointAt p i))

private theorem mapOrder (p : TreePoint) : (ordered p).map (repr p)=
    arms (small p 1).length (small p 2).length ((exceptional p).map (fun i => build (describe (pointAt p i)))) := by
  unfold ordered arms
  simp only [List.map_append]
  have a : (small p 1).map (repr p)=List.replicate (small p 1).length leaf := by
    apply repeatMap; intro i hi; simp [repr,(smallMem _ _ _).mp hi]
  have b : (small p 2).map (repr p)=List.replicate (small p 2).length edgeTree := by
    apply repeatMap; intro i hi; simp [repr,(smallMem _ _ _).mp hi]
  rw [a,b]
  apply congrArg (fun xs => List.replicate (small p 1).length leaf ++ List.replicate (small p 2).length edgeTree ++ xs)
  apply List.map_congr_left; intro i hi; have h := (exceptionalMem _ _).mp hi
  simp [repr,show mass (pointAt p i)≠1 by omega,show mass (pointAt p i)≠2 by omega]

theorem describes (p : TreePoint) : Iso p (top (real (build (describe p)))) ∧ WellFormed (describe p) := by
  rw [describe]
  split
  · rename_i j h
    have ih := describes (pointAt p j)
    exact ⟨buildRaise _ ▸ unaryIso p h ih.1,(wfRaise _).mpr ih.2⟩
  · rename_i h
    have actual : Iso p (top (real (listGraft ((ordered p).map (repr p))))) := by
      apply graftIso _ _ _ (List.length_map _) (orderNodup p) (orderAll p)
      intro i
      simp only [List.get_eq_getElem,List.getElem_map]
      let j := (ordered p)[i.val]'(by simpa using i.isLt)
      change Iso (pointAt p j) (top (real (repr p j)))
      unfold repr
      split
      · exact leafIso _ ‹_›
      · split
        · exact edgeIso _ ‹_›
        · exact (describes (pointAt p j)).1
    rw [mapOrder] at actual
    constructor
    · rw [build]
      change Iso p (top (real (listGraft (arms (small p 1).length (small p 2).length (((exceptional p).map (fun i => describe (pointAt p i))).map build)))))
      have e : ((exceptional p).map (fun i => describe (pointAt p i))).map build =
          (exceptional p).map (fun i => build (describe (pointAt p i))) := List.map_map
      rw [e]; exact actual
    · rw [WellFormed]; constructor
      · rw [List.length_map,orderLen]; intro eq
        obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp eq
        exact h j hj
      · intro f hf; rcases List.mem_map.mp hf with ⟨j,_,rfl⟩
        exact (describes (pointAt p j)).2
termination_by mass p
decreasing_by all_goals apply smaller

theorem nodeCount (p : TreePoint) : (build (describe p)).nodes.length=mass p := by
  have h := (isoMass (describes p).1).symm
  change mass (top (real (build (describe p))))=_ at h
  exact (NativeChildren.full _).symm.trans h

#print axioms describes
#print axioms nodeCount
end NativeChartExtraction
