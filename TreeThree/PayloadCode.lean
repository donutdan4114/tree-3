import TreeThree.DModel

/-! Both residual games can be bounded by the same code. The label
on a terminal is the size of its green payload. Other nodes are free.
The proof needs reflection only, since compression drops comparisons. -/
namespace TreeThree.PayloadCode
open NativeBranches FundingShapes EJ DModel Upper
open Small (E)

def language : Code := .tree .unit [.bag .unit]

def units (k : Nat) := Raw.bag (List.replicate k .unit)

def write : Obj → Raw
  | .bare => .node (some 0) (units 0) []
  | .blue T _ => .node (some 0) (units T.nodes.length) []
  | .one xs => .node none .unit (List.ofFn fun i => write (xs i))

theorem valid (x : Obj) : Valid language (write x) := by
  have leafOK (k) : Valid language (.node (some 0) (units k) []) := by
    refine .node (.inr rfl) ?_ (by simp)
    apply Valid.bag (a:=.unit)
    intro y m
    have e := (List.mem_replicate.mp m).2
    subst y
    exact .unit
  induction x with
  | bare => exact leafOK 0
  | blue T h => exact leafOK _
  | one xs ih =>
    refine .node (.inl rfl) Valid.unit ?_
    intro y m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact ih i

theorem size (x : Obj) : cost (write x) = (raw x).nodes.length := by
  have unitSize (k) : cost (units k) = k := by simp [units,cost,List.sum_replicate_nat]
  induction x with
  | bare => rw [write,cost,unitSize]; rfl
  | blue T h =>
    rw [write,cost,unitSize,raw,unary,GoucherSize.sizeGraft]
    simp [List.finRange,List.ofFn_succ]
  | one xs ih =>
    rw [write,cost,raw,GoucherSize.sizeGraft]
    simp [cost,List.finRange,List.map_ofFn,Function.comp_def,ih]

private theorem narrow {k l} (cmp : Emb (units k) (units l)) : k ≤ l := by
  obtain ⟨f,h,_⟩ := Emb.bag_iff.mp cmp
  simpa using NativeChildren.finiteInjection f h

private theorem decode {n m} {f : Fin n → Raw} {g : Fin m → Raw}
    (h : Match Emb (List.ofFn f) (List.ofFn g)) :
    ∃ j : Fin n → Fin m, (∀ i k, j i = j k → i = k) ∧ ∀ i, Emb (f i) (g (j i)) := by
  obtain ⟨d,inj,ok⟩ := h
  let a := Fin.cast (List.length_ofFn (f:=f)).symm
  let b := Fin.cast (List.length_ofFn (f:=g))
  refine ⟨b ∘ d ∘ a,?_,?_⟩
  · intro i k e
    have u : d (a i) = d (a k) := Fin.ext (show (d (a i)).val = (d (a k)).val from
      congrArg (fun x : Fin m => x.val) e)
    have w := congrArg Fin.val (inj _ _ u)
    exact Fin.ext w
  intro i
  have e := ok (a i)
  rw [List.get_ofFn,List.get_ofFn] at e
  exact e

def Free (p : Small.Bi) (x : Obj) := ¬ E p (real (raw x))

private theorem childFree {p : Small.Bi} {n : Nat} {xs : Fin n → Obj}
    (no : Free p (.one xs)) (i : Fin n) : Free p (xs i) := by
  rintro ⟨f⟩
  obtain ⟨g⟩ := (NativeBranches.exact ..).mp (rootChild (a:=fun j => raw (xs j)) i)
  exact no ⟨g.comp f⟩

def Ordered (p : Small.Bi) := ∀ {X Y : Bi}, ¬ Has X → ¬ Has Y →
  ¬ E p (real (unary B X)) → ¬ E p (real (unary B Y)) →
  X.nodes.length ≤ Y.nodes.length → Enters X Y

theorem reflect {p : Small.Bi} (order : Ordered p) {a b : Obj} (ha : Free p a) (hb : Free p b)
    (e : Emb (write a) (write b)) : Enters (raw a) (raw b) := by
  induction b generalizing a with
  | bare =>
    cases a with
    | bare => exact EChain.self _
    | blue T _ =>
      rcases Emb.node_iff.mp e with ⟨_,sub,_⟩|⟨_,m,_⟩
      · exact (Nat.not_le_of_gt (List.length_pos_of_mem T.root) (narrow sub)).elim
      contradiction
    | one xs =>
      rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨_,m,_⟩ <;> contradiction
  | blue T h =>
    cases a with
    | bare => exact hasRoot _
    | blue S k =>
      rcases Emb.node_iff.mp e with ⟨_,sub,_⟩|⟨_,m,_⟩
      · exact (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ e => e,
          fun _ => order k h ha hb (narrow sub)⟩)
      contradiction
    | one xs =>
      rcases Emb.node_iff.mp e with ⟨bad,_⟩|⟨_,m,_⟩ <;> contradiction
  | @one n xs ih =>
    have down (z) (m : z ∈ List.ofFn fun i => write (xs i)) (sub : Emb (write a) z) :
        Enters (raw a) (raw (.one xs)) := by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
      exact into (ih i ha (childFree hb i) sub) (rootChild (a:=fun j => raw (xs j)) i)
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
          fun i => ih (f i) (childFree ha i) (childFree hb _) (sub i)⟩)
      exact down z m v

#print axioms reflect
end TreeThree.PayloadCode
