import NativeKruskal
namespace StandardTree
open TreeResearch MinimalBad

private def tables (alphabet : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun x => x.elim0]
  | n+1 => alphabet.flatMap (fun head => (tables alphabet n).map (fun tail => Fin.cases head tail))

private theorem everyTable (alphabet : List α) (f : Fin n → α) (h : ∀ i, f i∈alphabet) :
    f∈tables alphabet n := by
  induction n with
  | zero =>
    simp only [tables,List.mem_singleton]
    funext i; exact i.elim0
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0,h 0,List.mem_map.mpr ⟨fun i => f i.succ,ih _ (fun i => h i.succ),?_⟩⟩
    funext i; induction i using Fin.cases <;> rfl

private def Laws (n : Nat) (m : Fin n → Fin n → Fin n) :=
  0<n ∧ (∀ x, m x x=x) ∧ (∀ x y, m x y=m y x) ∧
  (∀ x y z, m (m x y) z=m x (m y z)) ∧
  ∀ x y z, m x z=x → m y z=y → m x y=x ∨ m y x=y

private noncomputable def pack (n q : Nat) (c : Fin n → Fin q)
    (m : Fin n → Fin n → Fin n) : Option (Tree q) := by
  classical
  exact if h : Laws n m then some ⟨n,h.1,c,m,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩ else none

private noncomputable def level (q n : Nat) : List (Tree q) :=
  (tables (List.finRange q) n).flatMap (fun c =>
    (tables (tables (List.finRange n) n) n).filterMap (pack n q c))

private theorem atLevel (T : Tree q) : T∈level q T.n := by
  classical
  apply List.mem_flatMap.mpr
  refine ⟨T.colour,everyTable _ _ (fun i => memAll _),List.mem_filterMap.mpr ?_⟩
  refine ⟨T.meet,everyTable _ _ (fun _ => everyTable _ _ (fun _ => memAll _)),?_⟩
  have laws : Laws T.n T.meet := ⟨T.nonempty,T.idem,T.comm,T.assoc,T.ancestorsLinear⟩
  simp [pack,laws]

noncomputable def budget (q t : Nat) := (List.range (t+1)).flatMap (level q)
theorem inBudget (x : Tree q) (h : x.n≤t) : x∈budget q t :=
  List.mem_flatMap.mpr ⟨x.n,List.mem_range.mpr (by omega),atLevel x⟩

abbrev Permit (A : Tree q → Prop) (xs : List (Tree q)) := ∀ x∈xs, A x
def Unbounded (t : Nat) (A : Tree q → Prop) :=
  ∀ b, ∃ xs, TreeLegal t xs ∧ Permit A xs ∧ b≤xs.length

def residual (A : Tree q → Prop) (x y : Tree q) := A y ∧ ¬Nonempty (Embedding x y)

private theorem sumBound {n : Nat} {l : List Nat} (h : n∈l) : n≤l.sum := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|mem
    · simp
    · have := ih mem; simp; omega

private theorem extend {A : Tree q → Prop} (unb : Unbounded t A) :
    ∃ x : Tree q, A x ∧ x.n≤t ∧ Unbounded (t+1) (residual A x) := by
  classical
  apply Classical.byContradiction
  intro none
  have bound (x : Tree q) : ∃ b, A x → x.n≤t →
      ∀ ys, TreeLegal (t+1) ys → Permit (residual A x) ys → ys.length < b := by
    by_cases h : A x ∧ x.n≤t
    · have nu : ¬Unbounded (t+1) (residual A x) := fun u => none ⟨x,h.1,h.2,u⟩
      obtain ⟨b,fail⟩ := Classical.not_forall.mp nu
      exact ⟨b,fun _ _ ys le ok => Nat.lt_of_not_ge (fun big => fail ⟨ys,le,ok,big⟩)⟩
    · exact ⟨0,fun a b => False.elim (h ⟨a,b⟩)⟩
  let sizes := (budget q t).map (fun x => (bound x).choose)
  obtain ⟨xs,legal,permit,long⟩ := unb (sizes.sum+2)
  cases xs with
  | nil => simp at long
  | cons x tail =>
    obtain ⟨fit,bad,le⟩ := legal
    have small := (bound x).choose_spec (permit _ (by simp)) fit tail le (fun y hy =>
      ⟨permit y (List.mem_cons_of_mem x hy),bad y hy⟩)
    have cap : (bound x).choose≤sizes.sum := sumBound (List.mem_map.mpr ⟨x,inBudget _ fit,rfl⟩)
    simp at long; omega

private structure State (q : Nat) where
  turn : Nat
  remaining : Tree q → Prop
  unbounded : Unbounded turn remaining

theorem bounded (q t : Nat) (A : Tree q → Prop) : ¬Unbounded t A := by
  classical
  intro unb
  let move (s : State q) := (extend s.unbounded).choose
  let next (s : State q) : State q :=
    ⟨s.turn+1,residual s.remaining (move s),(extend s.unbounded).choose_spec.2.2⟩
  let s : Nat → State q := Nat.rec ⟨t,A,unb⟩ (fun _ old => next old)
  have nested {i j : Nat} {x : Tree q} (ij : i≤j) (hx : (s j).remaining x) : (s i).remaining x := by
    induction j with
    | zero => have eq : i=0 := by omega
              simpa [eq] using hx
    | succ j ih =>
      by_cases eq : i=j+1
      · simpa [eq] using hx
      · exact ih (by omega) hx.1
  apply friedmanKruskal q (fun i => move (s i))
  intro i j lt
  have alive := (extend (s j).unbounded).choose_spec.1
  exact (nested (i:=i+1) (j:=j) (x:=move (s j)) (by omega) alive).2

theorem attained (q t : Nat) (A : Tree q → Prop) :
    ∃ n, (∃ xs, TreeLegal t xs ∧ Permit A xs ∧ xs.length=n) ∧
         ∀ xs, TreeLegal t xs → Permit A xs → xs.length≤n := by
  classical
  have bound := bounded q t A
  obtain ⟨b,cap⟩ := Classical.not_forall.mp bound
  let upper (n : Nat) := ∀ xs, TreeLegal t xs → Permit A xs → xs.length≤n
  have existsCap : ∃ n, upper n := ⟨b,fun xs h a => by
    apply Nat.le_of_not_gt; intro gt; exact cap ⟨xs,h,a,by omega⟩⟩
  obtain ⟨n,ub,least⟩ := minimum existsCap
  refine ⟨n,?_,ub⟩
  cases n with
  | zero => exact ⟨[],trivial,fun _ none => False.elim (List.not_mem_nil none),rfl⟩
  | succ n =>
    apply Classical.byContradiction; intro fail
    have better : upper n := by
      intro xs h a
      have b := ub xs h a
      have ne : xs.length≠n+1 := fun eq => fail ⟨xs,h,a,eq⟩
      omega
    have := least n better; omega

theorem existsTREE (q : Nat) : ∃ n, IsTREE q n := by
  obtain ⟨n,⟨xs,h,_,len⟩,ub⟩ := attained q 1 (fun _ => True)
  exact ⟨n,⟨xs,h,len⟩,fun ys valid => ub ys valid (fun _ _ => trivial)⟩

noncomputable def TREE (q : Nat) : Nat := (existsTREE q).choose
theorem specification (q : Nat) : IsTREE q (TREE q) := (existsTREE q).choose_spec

theorem unique {q n : Nat} (h : IsTREE q n) : n=TREE q := by
  obtain ⟨⟨xs,legal,len⟩,ub⟩ := h
  obtain ⟨⟨ys,valid,peak⟩,bound⟩ := specification q
  have := bound xs legal
  have := ub ys valid
  omega

#print axioms attained
#print axioms specification
end StandardTree
