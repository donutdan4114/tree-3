import TreeThree.ExtraCapEnd

/-! A weighted version of FourLabels, simultaneously for all four
starting grammars. -/
namespace TreeThree.ExtraCap.Pool
open NativeBranches FundingShapes EJ DModel Upper
open Small (E)
open Fifth (Follow)
variable {b : Code} (pool : Pool b 4)

def write : Obj → Raw
  | .bare => .node (some 0) (pool.tag 0) []
  | .blue T _ => .node (some 0) (pool.tag T.nodes.length) []
  | .one xs => .node none .unit (List.ofFn fun i => write (xs i))

theorem writeValid {p Y : Small.Bi} (step : Follow p Y) {x : Obj}
    (hp : PayloadCode.Free p x) (hy : PayloadCode.Free Y x) : Valid (Lang b) (write pool x) := by
  have leafOK (k) (h : k < 4) : Valid (Lang b) (.node (some 0) ((pool.tag k)) []) :=
    .node (.inr rfl) (pool.valid k h) (by simp)
  induction x with
  | bare => exact leafOK 0 (by decide)
  | blue T h => exact leafOK _ (FourLabels.bounded step h hp hy)
  | one xs ih =>
    refine .node (.inl rfl) Valid.unit ?_
    intro y m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact ih i (PayloadCode.childFree hp i) (PayloadCode.childFree hy i)

theorem size {p Y : Small.Bi} (step : Follow p Y) (x : Obj)
    (hp : PayloadCode.Free p x) (hy : PayloadCode.Free Y x) : cost (write pool x) ≤ (DModel.raw x).nodes.length := by
  induction x with
  | bare => rw [write,cost]; have := pool.fee 0 (by decide); simp at this; rw [this]; exact Nat.le_refl _
  | blue T h =>
    have le := pool.fee _ (FourLabels.bounded step h hp hy)
    rw [write,cost,DModel.raw,FundingShapes.unary,GoucherSize.sizeGraft]
    simp [List.finRange,List.ofFn_succ]; omega
  | @one n xs ih =>
    rw [write,cost,DModel.raw,GoucherSize.sizeGraft]
    have card (l : List (Fin n)) :
        (l.map (fun i => cost (write pool (xs i)))).sum ≤ (l.map (fun i => (DModel.raw (xs i)).nodes.length)).sum := by
      induction l with
      | nil => simp
      | cons i l h =>
        simp only [List.map_cons,List.sum_cons]
        exact Nat.add_le_add (ih i (PayloadCode.childFree hp i) (PayloadCode.childFree hy i)) h
    simpa [cost,List.finRange,List.map_ofFn,Function.comp_def] using card (List.finRange n)

open PayloadCode (Ordered Free decode childFree)

theorem writeReflect {p Y : Small.Bi} (step : Follow p Y) (order : Ordered p) {a b : Obj}
    (ha : Free p a) (hb : Free p b) (ya : Free Y a) (yb : Free Y b)
    (e : Emb (write pool a) (write pool b)) : Enters (DModel.raw a) (DModel.raw b) := by
  induction b generalizing a with
  | bare =>
    cases a with
    | bare => exact EChain.self _
    | blue T h =>
      rcases Emb.node_iff.mp e with ⟨_,sub,_⟩|⟨_,m,_⟩
      · exact (Nat.not_le_of_gt (List.length_pos_of_mem T.root) (pool.reflect _ (FourLabels.bounded step h ha ya) 0 (by decide) sub)).elim
      contradiction
    | one xs =>
      rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨_,m,_⟩ <;> contradiction
  | blue T h =>
    cases a with
    | bare => exact hasRoot _
    | blue S k =>
      rcases Emb.node_iff.mp e with ⟨_,sub,_⟩|⟨_,m,_⟩
      · exact (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ e => e,
          fun _ => order k h ha hb (pool.reflect _ (FourLabels.bounded step k ha ya) _ (FourLabels.bounded step h hb yb) sub)⟩)
      contradiction
    | one xs =>
      rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨_,m,_⟩ <;> contradiction
  | @one n xs ih =>
    have down (z) (m : z ∈ List.ofFn fun i => write pool (xs i)) (sub : Emb (write pool a) z) :
        Enters (DModel.raw a) (DModel.raw (.one xs)) := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
      exact into (ih i ha (childFree hb i) ya (childFree yb i) sub) (rootChild (a:=fun j => DModel.raw (xs j)) i)
    cases a with
    | bare =>
      rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨z,m,h⟩
      · contradiction
      exact down z m h
    | blue S h =>
      rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨z,m,v⟩
      · contradiction
      exact down z m v
    | one ys =>
      rcases Emb.node_iff.mp e with ⟨_,_,k⟩|⟨z,m,v⟩
      · obtain ⟨f,inj,sub⟩ := decode k
        exact (constructorLaw ..).mpr (.inl ⟨rfl,f,inj,
          fun i => ih (f i) (childFree ha i) (childFree hb _) (childFree ya i) (childFree yb _) (sub i)⟩)
      exact down z m v


theorem red {x : Obj} (h : Has (DModel.raw x)) : Red (pool.write x) := by
  induction x with
  | bare => exact .tip _
  | blue => exact .tip _
  | one xs ih =>
    obtain ⟨i,k⟩ := hasNode.mp h
    exact .green (List.mem_ofFn.mpr ⟨i,rfl⟩) (ih i k)

def witness := graft C (fun _ : Fin 2 => leaf B)

theorem witnessSize : witness.nodes.length = 3 := rfl

theorem witnessOk {p Y : Small.Bi} (step : Follow p Y) :
    Fifth.allowed Small.hit p Y (real witness) := by
  have safe : DGoal.Safe (real witness) :=
    DModel.safe (hasNode.mpr ⟨0,EChain.self _⟩)
      (limitedNode (fun _ => limitedTag (k:=0) (by decide)))
  refine ⟨⟨safe.1.1,?_⟩,?_⟩
  · rcases (Fifth.ok step).1 with rfl|rfl
    · exact safe.1.2
    exact safe.2
  intro h
  have sz := ProfileTrees.mono h
  have := (Fifth.ok step).2.2
  change Y.n ≤ 3 at sz
  omega

theorem wide {x : Obj} (e : Enters witness (DModel.raw x)) (le : (DModel.raw x).nodes.length ≤ 3) :
    Wide (pool.write x) := by
  cases x with
  | bare =>
    have z := EChain.mono e
    change 3 ≤ 1 at z
    omega
  | blue T no =>
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,m⟩
    · contradiction
    exact (no (into (rootChild (a:=fun _ : Fin 2 => leaf B) 0) m)).elim
  | @one n xs =>
    have two : 2 ≤ n := by
      rcases (constructorLaw ..).mp e with ⟨_,f,inj,_⟩|⟨i,m⟩
      · exact NativeChildren.finiteInjection f inj
      have sz := EChain.mono m
      change 3 ≤ (DModel.raw (xs i)).nodes.length at sz
      rw [DModel.raw,GoucherSize.sizeGraft] at le
      by_contra bad
      have pos := i.isLt
      have eq : n = 1 := by omega
      subst n
      have k : i = 0 := Subsingleton.elim _ _
      subst i
      simp [List.finRange,List.ofFn_succ] at le
      omega
    rw [write]
    generalize eq : List.ofFn (fun i => pool.write (xs i)) = l
    have len := congrArg List.length eq
    rw [List.length_ofFn] at len
    cases l with
    | nil => simp at len; omega
    | cons a l =>
      cases l with
      | nil => simp at len; omega
      | cons => exact ⟨_,_,_,rfl⟩

#print axioms writeReflect
#print axioms wide
end TreeThree.ExtraCap.Pool
