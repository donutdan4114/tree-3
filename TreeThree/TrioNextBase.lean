import TreeThree.TrioMoreNatural

/-! Residual games of ordinary triples, with no extra labels or frame. -/
namespace TreeThree.TrioNext
open TreeResearch GlobalExchange
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three pair triple)
open Profile (Present)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail ys : List Trio} {t b k n j r : Nat} {P : Trio → Prop}

theorem law : Profile.Law Match where
  refl _ := ⟨id,Function.injective_id,fun _ => ProfileTrees.law.refl _⟩
  trans := by
    rintro _ _ _ ⟨f,i,m⟩ ⟨g,l,u⟩
    exact ⟨g ∘ f,l.comp i,fun k => ProfileTrees.law.trans (m k) (u _)⟩

theorem mono (e : Match x y) : cost x ≤ cost y := by
  obtain ⟨f,inj,m⟩ := e
  let p := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  have h : ∑ i, (x i).n ≤ ∑ i, (y i).n := by
    rw [←Equiv.sum_comp p (fun i => (y i).n)]
    exact Finset.sum_le_sum (fun i _ => ProfileTrees.mono (m i))
  simpa [Fin.sum_univ_succ,cost,Nat.add_assoc] using h

def Opt (t : Nat) (P : Trio → Prop) (xs : List Trio) :=
  Play t xs ∧ (∀ x ∈ xs, P x) ∧ ∀ ys, Play t ys → (∀ y ∈ ys, P y) → ys.length ≤ xs.length

def Live (P : Trio → Prop) (pre : List Trio) (x : Trio) :=
  P x ∧ ∀ y ∈ pre, ¬ Match y x

theorem ofMaximum (h : Trio.Maximum P t n) (play : Play t xs)
    (all : ∀ x ∈ xs, P x) (len : xs.length = n) : Opt t P xs :=
  ⟨play,all,by rw [len]; exact h.2⟩

theorem Opt.suffix (opt : Opt t P (pre++tail)) :
    Opt (t+pre.length) (Live P pre) tail := by
  obtain ⟨a,d,c⟩ := splitLegal opt.1
  refine ⟨d,fun x m => ⟨opt.2.1 _ (List.mem_append_right _ m),fun y u => c y u x m⟩,?_⟩
  intro ys leg allow
  have h := DecimalExchange.join a leg (fun y u x m => (allow x m).2 y u)
  have cap := opt.2.2 _ h (by
    intro x m
    rcases List.mem_append.mp m with k|k
    · exact opt.2.1 x (List.mem_append_left _ k)
    exact (allow x k).1)
  simpa only [List.length_append,Nat.add_le_add_iff_left] using cap

theorem Opt.maxed (opt : Opt t P xs) : Profile.Maxed Match cost P t xs := by
  refine ⟨Profile.necessary opt.1,opt.2.1,?_⟩
  intro x a h
  obtain ⟨ys,p,leg⟩ := Profile.sufficient law h
  have cap := opt.2.2 ys leg (by
    intro y m
    rcases List.mem_cons.mp (p.mem_iff.mpr m) with rfl|m
    · exact a
    exact opt.2.1 y m)
  rw [←p.length_eq,List.length_cons] at cap
  omega

/-- Count distinct alternatives represented in the observed continuation. -/
theorem count {α : Type} [Fintype α] (f : α → Trio)
    (present : ∀ i, Present Match xs (f i))
    (inj : ∀ i j, Match (f i) (f j) → Match (f j) (f i) → i = j) :
    Fintype.card α ≤ xs.length := by
  have hit (i) : ∃ k : Fin xs.length, Match (f i) (xs.get k) ∧ Match (xs.get k) (f i) := by
    obtain ⟨y,m,u,v⟩ := present i
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp m
    exact ⟨k,u,v⟩
  choose g h using hit
  have distinct : Function.Injective g := by
    intro i j eq
    have l := h i
    rw [eq] at l
    exact inj i j (law.trans l.1 (h j).2) (law.trans (h j).1 l.2)
  simpa using Fintype.card_le_of_injective g distinct

theorem trim (T : Tree 1) (lo : 1 ≤ n) (hi : n ≤ T.n) :
    ∃ U : Tree 1, U.n = n ∧ E U T := by
  let v : Fin T.n := ⟨0,T.nonempty⟩
  obtain ⟨e⟩ := (ColourOpening.hit (T.colour v) T).mpr ⟨v,rfl⟩
  obtain ⟨U,s,_,g,_⟩ := MarkedPruning.interpolate e lo hi
  exact ⟨U,s,⟨g⟩⟩

/-- A permissible move allows independent pruning of its components
to lower bounds with total b. -/
def Prunable (P : Trio → Prop) (b : Nat) := ∀ x, P x →
  ∃ d : Fin 3 → Nat, d 0 + d 1 + d 2 = b ∧
    (∀ i, 1 ≤ d i ∧ d i ≤ 3 ∧ d i ≤ (x i).n) ∧
    ∀ y : Trio, (∀ i, d i ≤ (y i).n ∧ (y i).n ≤ (x i).n) → P y

theorem pairPrune : Prunable Pair 7 := by
  rintro x ⟨i,s,h⟩
  refine ⟨fun j => if j = i then 1 else 3,?_,?_,?_⟩
  · clear s h
    revert i
    decide
  · intro j
    by_cases m : j=i
    · subst j; simp [s]
    simp [m,h _ m]
  intro y l
  have m := l i
  exact ⟨i,by simp [s] at m; omega,fun j ne => by simpa [ne] using (l j).1⟩

theorem triplePrune : Prunable Three 9 :=
  fun _ h => ⟨fun _ => 3,rfl,fun i => ⟨(by decide : 1 ≤ 3),le_rfl,h i⟩,fun _ g i => (g i).1⟩

theorem interpolate (d : Fin 3 → Nat) (h : ∀ i, 1 ≤ d i ∧ d i ≤ (x i).n)
    (lo : d 0 + d 1 + d 2 ≤ k) (hi : k ≤ cost x) :
    ∃ y : Trio, (∀ i, d i ≤ (y i).n ∧ (y i).n ≤ (x i).n) ∧ cost y = k ∧ Match y x := by
  have m0 := h 0
  have m1 := h 1
  have m2 := h 2
  unfold cost at hi
  let i := min (x 0).n (k - d 1 - d 2)
  let j := min (x 1).n (k - i - d 2)
  let r := k - i - j
  have a : d 0 ≤ i ∧ i ≤ (x 0).n := by omega
  have u : d 1 ≤ j ∧ j ≤ (x 1).n := by omega
  have v : d 2 ≤ r ∧ r ≤ (x 2).n := by omega
  obtain ⟨A,e,g⟩ := trim (x 0) (m0.1.trans a.1) a.2
  obtain ⟨B,f,q⟩ := trim (x 1) (m1.1.trans u.1) u.2
  obtain ⟨C,r',z⟩ := trim (x 2) (m2.1.trans v.1) v.2
  let y : Trio := ![A,B,C]
  refine ⟨y,?_,?_,id,Function.injective_id,?_⟩
  · intro l
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) l with rfl|rfl|rfl
    · change d 0 ≤ A.n ∧ A.n ≤ (x 0).n; rwa [e]
    · change d 1 ≤ B.n ∧ B.n ≤ (x 1).n; rwa [f]
    change d 2 ≤ C.n ∧ C.n ≤ (x 2).n; rwa [r']
  · change A.n + B.n + C.n = k
    omega
  intro l
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) l with rfl|rfl|rfl
  · exact g
  · exact q
  exact z

theorem Prunable.between (p : Prunable P b) (h : P x) (lo : b ≤ k) (hi : k ≤ cost x) :
    ∃ y, P y ∧ cost y = k ∧ Match y x := by
  obtain ⟨d,l,h,s⟩ := p x h
  obtain ⟨y,c,m,e⟩ := interpolate d (fun i => ⟨(h i).1,(h i).2.2⟩) (by omega) hi
  exact ⟨y,s y c,m,e⟩

#print axioms Prunable.between
#print axioms count
end TreeThree.TrioNext
