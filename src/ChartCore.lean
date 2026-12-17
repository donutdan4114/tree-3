import NativeComb
import CombReplay
import MinimalBad
import proofs.Basic

namespace ChartCore
open NativeComb (tree arity)
open NativeBranches (real)
open TreeResearch

def spine (initial : Nat) (runs : List Nat) : List Bool :=
  List.replicate initial false ++ runs.flatMap (fun n => true :: List.replicate n false)

theorem spineWord (a : Nat) (xs : List Nat) : (spine a xs).map arity=CombReplay.word a xs := by
  have tail (ys : List Nat) : ((ys.flatMap (fun n => true::List.replicate n false)).map arity)=CombReplay.suffix ys := by
    induction ys with
    | nil => rfl
    | cons n ns ih => simp [CombReplay.suffix,List.flatMap_cons,ih,CombReplay.ones,arity]
  simp [spine,CombReplay.word,CombReplay.ones,tail,arity]

noncomputable def code (label K : Nat) (xs : List Nat) := real (tree (spine label ((K-1-label)::xs)))

theorem nativeChart {i j K : Nat} {xs ys : List Nat} (hi : i<K) (hj : j<K) (width : xs.length=ys.length)
    (e : Nonempty (Embedding (code i K xs) (code j K ys))) : i=j ∧ CombReplay.fits xs ys := by
  have h := (NativeComb.nativeWords ..).mp e
  rw [spineWord,spineWord] at h
  exact CombReplay.chartReflection hi hj width h

theorem codeSize (xs : List Nat) (hi : i<K) : (code i K xs).n=xs.sum+K+2*xs.length+2 := by
  rw [code]
  change (tree _).nodes.length=_
  rw [NativeComb.sizeTree,spineWord]; exact CombReplay.chartCost hi xs

/-- Every move of the original native list is replayed. The supplied chart
need only describe that list and its comparisons. -/
theorem replay {xs : List (Tree 1)} (labels : Tree 1 → Nat) (coords : Tree 1 → List Nat)
    (K D t : Nat) (good : TreeLegal t xs) (inRange : ∀ x∈xs, labels x<K)
    (width : ∀ x∈xs, (coords x).length=D) (cost : ∀ x∈xs, (coords x).sum≤x.n)
    (chart : ∀ x∈xs, ∀ y∈xs, labels x=labels y → CombReplay.fits (coords x) (coords y) →
      Nonempty (Embedding x y)) :
    TreeLegal (t+(K+2*D+2)) (xs.map (fun x => code (labels x) K (coords x))) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    have h := inRange x (by simp)
    refine ⟨?_,?_,?_⟩
    · rw [codeSize _ h,width x (by simp)]
      have := cost x (by simp); have := good.1; omega
    · intro y hy emb
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      have mem := List.mem_cons_of_mem x hz
      obtain ⟨same,fit⟩ := nativeChart h (inRange _ mem)
        ((width x (by simp)).trans (width z mem).symm) emb
      exact good.2.1 z hz (chart x (by simp) z mem same fit)
    · have tail := ih (t:=t+1) good.2.2 (fun z hz => inRange z (List.mem_cons_of_mem x hz))
        (fun z hz => width z (List.mem_cons_of_mem x hz)) (fun z hz => cost z (List.mem_cons_of_mem x hz))
        (fun a ha b hb => chart a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tail

private theorem onto {n : Nat} (f : Fin n → Fin n) (inj : ∀ i j, f i=f j → i=j) (y : Fin n) :
    ∃ i, f i=y := by
  classical
  apply Classical.byContradiction; intro none
  let seq (i : Nat) := if h : i<n then (f ⟨i,h⟩).val else y.val
  have bound (i : Nat) (_ : i≤n) : seq i<n := by dsimp [seq]; split <;> exact Fin.isLt _
  obtain ⟨i,j,ij,small,eq⟩ := MinimalBad.pigeon n seq bound
  have ib : i<n := by omega
  by_cases jb : j<n
  · simp [seq,ib,jb] at eq
    have impossible := congrArg Fin.val (inj ⟨i,ib⟩ ⟨j,jb⟩ (Fin.ext eq))
    exact (Nat.ne_of_lt ij) impossible
  · exact none ⟨⟨i,ib⟩,Fin.ext (by simpa [seq,ib,jb] using eq)⟩

/-- Incidence step of Lemma 6. The geometric existence and separation hypotheses
remain to be proved for the long runs extracted from an arbitrary native tree. -/
theorem uniqueTarget {n : Nat} (uses : Fin n → Fin n → Prop) (hit : ∀ i, ∃ j, uses i j)
    (disjoint : ∀ i k j, uses i j → uses k j → i=k) :
    ∃ assignment : Fin n → Fin n, (∀ i j, uses i j ↔ assignment i=j) ∧
      (∀ j, ∃ i, assignment i=j) := by
  classical
  let f (i : Fin n) := (hit i).choose
  have yes (i : Fin n) : uses i (f i) := (hit i).choose_spec
  have inj (i j : Fin n) (eq : f i=f j) : i=j := disjoint i j _ (yes i) (eq.symm ▸ yes j)
  refine ⟨f,?_,onto f inj⟩
  intro i j
  constructor
  · intro used
    obtain ⟨k,eq⟩ := onto f inj j
    have ik := disjoint i k j used (eq ▸ yes k)
    simpa [ik] using eq
  · intro eq; exact eq ▸ yes i

theorem spacing {a b : Nat} (emb : 1024*a≤1024*b+34) : a≤b := by omega
#print axioms replay
#print axioms uniqueTarget
end ChartCore
