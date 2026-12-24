import TreeThree.GuardWidth

/-! Play a preliminary game inside three forks before the rows with
two forks and a padded tag. Even singleton payloads are permitted. -/
noncomputable section
namespace TreeThree.GuardPrefix
open TreeResearch GlobalExchange
open ProfileTrees (E)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three triple)
open GoucherRuns (weak weakGrow)
open GuardPair (fork forkSize forkBig cancel Safe reject)
open GuardTriple (gain)
open MarkerGrowth (iterate)
open RayShape (tip up tipSize upSize upIn)

variable {A B T : Tree 1} {x y t s : Nat} {p q : Trio}

theorem extend {ts : List (Tree 1)} (ok : TreeLegal s (A::ts)) (fit : A.n+1 ≤ t)
    (h : s ≤ t) : TreeLegal t (up A :: A :: ts) := by
  have e : TreeLegal t (A::ts) := relax ok h
  refine insertExtension (le:=E) (w:=Tree.n) (fun a b => ProfileTrees.law.trans a b) e ?_ (upIn A) ?_
  · rw [upSize]; omega
  intro a
  have m := ProfileTrees.mono a
  rw [upSize] at m
  omega

theorem weakStep (x : Nat) : weak x + 1 ≤ weak (x+1) := by
  obtain ⟨ts,ok,_,len⟩ := (peakSpec (x+1) (fun _ : Tree 1 => True)).1
  change ts.length = weak x at len
  cases ts with
  | nil => rw [List.length_nil] at len; have := weakGrow x; omega
  | cons A ts =>
    have a := ok.1
    have e := extend (t:=x+1+1) ok (by omega) (by omega)
    rw [←len]
    exact (peakSpec (x+1+1) (fun _ : Tree 1 => True)).2 _ e (fun _ _ => trivial)

def wrap (A : Tree 1) (p : Trio) : Trio := fun i => fork A (p i)

theorem price (A p) : cost (wrap A p) = 3*A.n+3+cost p := by
  simp only [cost,wrap,forkSize]
  omega

theorem reflect (e : Match (wrap A p) (wrap A q)) : Match p q := by
  obtain ⟨f,inj,h⟩ := e
  exact ⟨f,inj,fun i => cancel (h i)⟩

theorem separate (avoid : Safe A T) (h : TrioMore.Pair q) :
    ¬ Match (wrap A p) (GuardTriple.move A T q) := by
  obtain ⟨i,a,_⟩ := h
  rintro ⟨f,inj,m⟩
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
  have v := m j
  simp only [wrap,GuardTriple.move,a,if_true] at v
  exact reject avoid v

theorem pack {xs : List Trio} (ok : Play s xs) (fit : 3*A.n+3+s ≤ t) :
    Play t (xs.map (wrap A)) := by
  induction xs generalizing t s with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨?_,?_,ih ok.2.2 (by omega)⟩
    · change cost (wrap A p) ≤ t
      rw [price]
      have := ok.1
      omega
    intro q m e
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
    exact ok.2.1 q h (reflect e)

/-- The exact cost of the wrapper is 3*x+6, regardless of the prefix. -/
theorem prepend {xs : List Trio} (ok : Play s xs) (hy : 10 ≤ y)
    (fit : 3*x+6+s ≤ t) (paid : 3*x+3*y+13 ≤ t+xs.length) :
    ∃ zs, Play t zs ∧ (∀ z ∈ zs, Three z) ∧
      xs.length + (4*iterate gain (weak x) y+6) ≤ zs.length ∧
      ∃ A : Tree 1, A.n = x+1 ∧ ∃ tail, zs = xs.map (wrap A) ++ tail := by
  obtain ⟨tags,leg,_,len⟩ := (peakSpec (x+1) (fun _ : Tree 1 => True)).1
  change tags.length = weak x at len
  have big := weakGrow x
  cases tags with
  | nil => rw [List.length_nil] at len; omega
  | cons A tags =>
    have exactSize : A.n = x+1 := by
      have b := leg.1
      by_contra ne
      have e := extend leg (t:=x+1) (by omega) le_rfl
      have c := (peakSpec (x+1) (fun _ : Tree 1 => True)).2 _ e (fun _ _ => trivial)
      change (up A :: A :: tags).length ≤ weak x at c
      rw [List.length_cons,len] at c
      omega
    have avoid : ∀ T ∈ A::tags, Safe A T := by
      intro T m
      rcases List.mem_cons.mp m with rfl|u
      · exact Or.inl rfl
      exact Or.inr (leg.2.1 _ u)
    obtain ⟨ys,after,low,seen⟩ := GuardTriple.blocks
      (t:=t+(xs.map (wrap A)).length) leg avoid (by rw [len]; omega) hy
      (by rw [List.length_map]; omega)
    refine ⟨_,DecimalExchange.join (pack ok (A:=A) (t:=t) (by omega)) after ?_,
      ?_,?_,A,exactSize,ys,rfl⟩
    · intro p m q n e
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
      obtain ⟨T,a,q,h,rfl⟩ := seen _ n
      exact separate (avoid T a) h e
    · intro z m
      rcases List.mem_append.mp m with h|h
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
        exact fun i => forkBig A (p i)
      obtain ⟨T,_,p,_,rfl⟩ := seen _ h
      exact GuardTriple.allow _ _ _
    rw [List.length_append,List.length_map,←len]
    exact Nat.add_le_add_left low _

def start : Trio := ![up tip,up tip,tip]
def lone (T : Tree 1) : Trio := ![T,tip,tip]

theorem startCost : cost start = 5 := by
  change (up tip).n + (up tip).n + tip.n = 5
  simp

private theorem loneReflect (e : Match (lone A) (lone B)) : E A B := by
  obtain ⟨f,_,h⟩ := e
  have a := h 0
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) (f 0) with z|z|z
  · rw [z] at a; exact a
  · rw [z] at a; exact ProfileTrees.law.trans (show E A tip from a) (RayShape.tipIn _)
  rw [z] at a; exact ProfileTrees.law.trans (show E A tip from a) (RayShape.tipIn _)

private theorem miss (T) : ¬ Match start (lone T) := by
  rintro ⟨f,inj,h⟩
  have no (a : E (up tip) tip) : False := by
    have m := ProfileTrees.mono a
    simp at m
  have only (i : Fin 3) (a : E (up tip) (lone T (f i))) : f i = 0 := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) (f i) with z|z|z
    · exact z
    · rw [z] at a; exact (no a).elim
    rw [z] at a; exact (no a).elim
  exact (by decide : (0:Fin 3) ≠ 1) (inj ((only 0 (h 0)).trans (only 1 (h 1)).symm))

private theorem run {ts : List (Tree 1)} (ok : TreeLegal s ts) :
    Play (s+2) (ts.map lone) := by
  induction ts generalizing s with
  | nil => trivial
  | cons A ts ih =>
    refine ⟨?_,?_,ih ok.2.2⟩
    · change A.n+tip.n+tip.n ≤ s+2
      rw [tipSize]
      have := ok.1
      omega
    intro q m e
    obtain ⟨B,h,rfl⟩ := List.mem_map.mp m
    exact ok.2.1 B h (loneReflect e)

theorem seed : ∃ xs, Play 5 (start::xs) ∧ xs.length = weak 3 := by
  obtain ⟨ts,ok,_,len⟩ := (peakSpec 4 (fun _ : Tree 1 => True)).1
  refine ⟨ts.map lone,⟨startCost.le,?_,run ok⟩,by rw [List.length_map,len]; rfl⟩
  intro q m
  obtain ⟨B,_,rfl⟩ := List.mem_map.mp m
  exact miss B

theorem bound (hy : 10 ≤ y) (fit : 3*x+11 ≤ t)
    (paid : 3*x+3*y+13 ≤ t+(weak 3+1)) :
    weak 3 + 1 + (4*iterate gain (weak x) y+6) ≤ triple t := by
  obtain ⟨xs,ok,len⟩ := seed
  obtain ⟨zs,play,allow,low,_⟩ := prepend (x:=x) ok hy (by omega : 3*x+6+5 ≤ t)
    (by rw [List.length_cons,len]; exact paid)
  rw [List.length_cons,len] at low
  exact low.trans ((TrioMore.tripleSpec t).2 zs play allow)

def index := 281474976710652
def input := index+1
def length := iterate gain (weak index) input

theorem actual : weak 3 + 1 + (4*length+6) ≤ triple Trio.initial :=
  bound (x:=index) (y:=input) (by decide) (by decide) (by rw [WeakExact.value]; decide)

#print axioms weakStep
#print axioms prepend
#print axioms seed
#print axioms bound
#print axioms actual
end TreeThree.GuardPrefix
end
