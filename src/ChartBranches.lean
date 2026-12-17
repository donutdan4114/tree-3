import NativeCharts
import BinaryFunding
namespace ChartBranches
open StandardTree NativeChildren BinarySpine
open NativeGraft (comp)
open NativeBranches (real Enters)
open NativeComb (Mono leaf)
open BinaryNative (top)
open SortedFans (uniform Ideal edgeTree cherry path3)

theorem region (p : Point q) (x : V p.tree) (under : Anc p.tree p.root x) :
    Below (⟨p.tree,x⟩ : Point q) p :=
  ⟨⟨id,fun h => trans under h,fun _ _ eq => eq,fun _ => rfl,fun _ _ => rfl⟩⟩

theorem leafIn (p : TreePoint) : Below (top (real leaf)) p := by
  apply NativeGraft.assign (n:=0) (ks:=Fin.elim0) (Subsingleton.elim _ _) Fin.elim0
  · intro i; exact i.elim0
  · intro i; exact i.elim0

theorem leafOut (p : TreePoint) (empty : (branches p).length=0) : Below p (top (real leaf)) := by
  have impossible (i : Branch p) : False := by have := (index p i).isLt; omega
  apply glue (Subsingleton.elim _ _) (fun i => (impossible i).elim)
  · intro i; exact (impossible i).elim
  · intro i; exact (impossible i).elim

theorem edgesIn (p : TreePoint) (nonempty : 0<(branches p).length) : Below (top (real edgeTree)) p := by
  let j := (branches p).get ⟨0,nonempty⟩
  apply NativeGraft.assign (n:=1) (ks:=fun _ => leaf) (Subsingleton.elim _ _) (fun _ => j)
  · exact fun i k _ => Subsingleton.elim _ _
  · exact fun _ => leafIn _

def multi (p : TreePoint) := 2≤(branches p).length

theorem cherryIn (p : TreePoint) (many : multi p) : Below (top (real cherry)) p := by
  let ix (i : Fin 2) : Fin (branches p).length := ⟨i.val,Nat.lt_of_lt_of_le i.isLt many⟩
  apply NativeGraft.assign (ks:=CompilerMarkers.pairKids leaf leaf) (Subsingleton.elim _ _)
    (fun i => (branches p).get (ix i))
  · intro i j eq
    exact Fin.ext (congrArg (fun z : Fin (branches p).length => z.val) (getInj (branchesNodup p) eq))
  · intro i; unfold CompilerMarkers.pairKids; split <;> exact leafIn _

theorem pathIn {p : TreePoint} (j : Branch p) (next : 0<(branches (pointAt p j)).length) :
    Below (top (real path3)) p := by
  apply NativeGraft.assign (n:=1) (ks:=fun _ => edgeTree) (Subsingleton.elim _ _) (fun _ => j)
  · exact fun i k _ => Subsingleton.elim _ _
  · exact fun _ => edgesIn _ next

theorem bigObstruction (p : TreePoint) (big : 3≤mass p) :
    Below (top (real cherry)) p ∨ Below (top (real path3)) p := by
  have split := NativeChildren.split p
  cases l : branches p with
  | nil => simp [l] at split; omega
  | cons j rest =>
    cases rest with
    | nil =>
      right; apply pathIn j
      apply Nat.lt_of_not_ge; intro z
      have eq : branches (pointAt p j)=[] := List.length_eq_zero_iff.mp (by omega)
      have inner := NativeChildren.split (pointAt p j)
      simp [eq] at inner
      simp [l,inner] at split; omega
    | cons k more => left; apply cherryIn; simp [multi,l]

noncomputable def rich (Q : Mono) (p : TreePoint) := by
  classical exact (branches p).filter (fun i => decide (Below (top (real Q)) (pointAt p i)))

theorem richMem (Q : Mono) (p : TreePoint) (i : Branch p) :
    i∈rich Q p ↔ Below (top (real Q)) (pointAt p i) := by classical simp [rich,inBranches]

/-- A cut in the uniform-Q ideal uses at most its number of vertices in
different arms. The conclusion is about an arbitrary subtree of a survivor. -/
theorem richBound {cut : TreeResearch.Tree 1} {Q : Mono} (inIdeal : Ideal Q cut) {v : Nat}
    (fits : cut.n≤v) (p : TreePoint) (survives : ¬Below (top cut) p) : (rich Q p).length<v := by
  classical
  apply Nat.lt_of_not_ge; intro enough
  obtain ⟨n,emb⟩ := inIdeal
  have orig := BinaryNative.whole.mpr emb
  let ls := rich Q p
  have nd : ls.Nodup := (branchesNodup p).filter _
  have srcSize : (branches (top cut)).length≤v := by
    have a := atMost (top cut); rw [NativeChildren.full] at a; omega
  let at_ (i : Fin ls.length) := ls.get i
  have carries (i : Fin ls.length) : Below (top (real Q)) (pointAt p (at_ i)) :=
    (richMem _ _ _).mp (ls.get_mem i)
  let armBack (j : Branch (top (real (uniform Q n)))) :
      Below (pointAt (top (real (uniform Q n))) j) (top (real Q)) := by
    have map := (NativeGraft.childMaps 0 (fun _ : Fin n => Q) (NativeGraft.unchild j)).2
    rw [NativeGraft.childUnchild] at map; exact map
  apply survives
  rcases (nativeMatchOrDive ..).mp orig with ⟨_,g,_,sub⟩|⟨j,d⟩
  · let ix (i : Branch (top cut)) : Fin ls.length :=
      ⟨(index (top cut) i).val,Nat.lt_of_lt_of_le (index _ i).isLt (Nat.le_trans srcSize enough)⟩
    apply glue (Subsingleton.elim _ _) (fun i => at_ (ix i))
    · intro i k eq
      exact BinaryClassification.indexInj _ (congrArg (fun u : Fin ls.length => u.val) (getInj nd eq))
    · exact fun i => comp (comp (sub i) (armBack (g i))) (carries (ix i))
  · have exists_ : 0<ls.length := Nat.lt_of_lt_of_le cut.nonempty (Nat.le_trans fits enough)
    let k : Fin ls.length := ⟨0,exists_⟩
    apply (nativeMatchOrDive ..).mpr; right
    exact ⟨at_ k,comp (comp d (armBack j)) (carries k)⟩

noncomputable def exceptional (p : TreePoint) := (branches p).filter (fun i => decide (3≤mass (pointAt p i)))
theorem exceptionalMem (p : TreePoint) (i : Branch p) : i∈exceptional p ↔ 3≤mass (pointAt p i) := by
  simp [exceptional,inBranches]

theorem exceptionalBound (p : TreePoint) {v : Nat} (c r : TreeResearch.Tree 1)
    (cf : c.n≤v) (rf : r.n≤v) (ci : Ideal cherry c) (ri : Ideal path3 r)
    (ca : ¬Below (top c) p) (ra : ¬Below (top r) p) : (exceptional p).length<2*v := by
  have bound := count (ys:=rich cherry p++rich path3 p) ((branchesNodup p).filter _ :
    (exceptional p).Nodup) (by
      intro i hi
      rcases bigObstruction (pointAt p i) ((exceptionalMem _ _).mp hi) with a|b
      · exact List.mem_append_left _ ((richMem _ _ _).mpr a)
      · exact List.mem_append_right _ ((richMem _ _ _).mpr b))
  have a := richBound ci cf p ca; have b := richBound ri rf p ra
  change (exceptional p).length≤(rich cherry p++rich path3 p).length at bound
  rw [List.length_append] at bound; omega

#print axioms exceptionalBound
end ChartBranches
