import CubeCost

/-! Induction on the three Cantor coefficients. The fixed groups,
tags and digits are part of the invariant and paid from one reserve. -/
noncomputable section
namespace TreeBounds.Cube
open Rose OrdinalTrees DigitClock CombClock NestedClock
open scoped Ordinal

private theorem drop {α : Type} {R : α → α → Prop} {ps qs : List α} (pre : List α)
    (h : List.Forall₂ R (pre ++ ps) (pre ++ qs)) : List.Forall₂ R ps qs := by
  induction pre with
  | nil => exact h
  | cons _ _ ih => exact ih (List.forall₂_cons.mp h).2

private theorem excluded {p u v : List ℕ} {i j : ℕ} (lt : j < i)
    (cmp : List.Forall₂ (· ≤ ·) (p ++ i::u) (p ++ j::v)) : False := by
  induction p with
  | nil => exact (Nat.not_le.mpr lt) (List.forall₂_cons.mp cmp).1
  | cons _ _ ih => exact ih (List.forall₂_cons.mp cmp).2

private theorem funds {p : List ℕ} {x a : ℕ} (bd : ∀ d∈p,d≤x) (ha : a ≤ x) :
    ∀ d∈p++[a], d≤x := by
  intro d hd
  rcases List.mem_append.mp hd with h|h
  · exact bd d h
  · obtain rfl := List.mem_singleton.mp h
    exact ha


variable (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3))

def Shape (gs : Groups) (ps : Tags) (p : List ℕ) (m n i : ℕ) (u : Tree 3) :=
  ∃ (a : List ℕ) (ss : Tags) (rs : Groups) (w : List ℕ),
    a.length = i ∧ ss.length = n ∧ rs.length = m ∧
    u = (store hi lo (gs ++ (ps ++ (p ++ a)::ss)::rs)).tree [] w

theorem separate {m n i k j : ℕ} {gs ps p u v} (lt : j < k)
    (left : Shape hi lo gs ps (p++[k]) m n i u) (right : Shape hi lo gs ps (p++[j]) m n i v) :
    ¬ Embeds u v := by
  intro e
  obtain ⟨a,ss,rs,w,la,ls,lr,rfl⟩ := left
  obtain ⟨b,ts,us,z,lb,lt',lu,rfl⟩ := right
  have all := decode hi lo (by simp [lr,lu]) e
  have outer := (List.forall₂_cons.mp (drop gs all)).1
  have inner := ((pileReflect outer).2 (by simp [ls,lt'])).1
  have cmp := (List.forall₂_cons.mp (drop ps inner)).1
  simp only [List.append_assoc,List.cons_append,List.nil_append] at cmp
  exact excluded lt ((reflect cmp).2 (by simp [la,lb]))

def Rich (gs : Groups) (ps : Tags) (p : List ℕ) (m n i y start : ℕ) :=
  ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
    (∀ u∈xs, Shape hi lo gs ps p m n i u) ∧ vault y < xs.length

def Builds (m n i : ℕ) :=
  ∀ (gs : Groups) (ps : Tags) (p : List ℕ) (x start : ℕ), 1000 ≤ x →
    gs.length+m ≤ x → Allowed gs x → ps.length+n ≤ x →
    PaidTags ps x → p.length+i ≤ x → (∀ d∈p,d≤x) →
    FixedRegisters.coreCost hi lo + vault x ≤ start →
    Rich hi lo gs ps p m n i (F (idx m n i) x) start
private theorem repeatSteps {m n i : ℕ} (prev : Builds hi lo m n i)
    (gs : Groups) (ps : Tags) (p : List ℕ) (q : ℕ) :
    ∀ x start : ℕ, 1000 ≤ x → gs.length+m ≤ x → Allowed gs x → ps.length+n ≤ x → PaidTags ps x → p.length+(i+1) ≤ x →
    (∀ d∈p,d≤x) → q ≤ x → FixedRegisters.coreCost hi lo + vault x ≤ start →
    ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
      (∀ u∈xs, ∃ d < q+1, Shape hi lo gs ps (p++[d]) m n i u) ∧
      vault ((F (idx m n i))^[q+1] x) < xs.length := by
  induction q with
  | zero =>
    intro x start hx gLen paid len funds' len' bd _ ready
    obtain ⟨xs,fit,bad,forms,cost⟩ := prev gs ps (p++[0]) x start hx gLen paid len funds'
      (by simp; omega) (funds bd (by omega)) ready
    exact ⟨xs,fit,bad,fun u hu => ⟨0,by decide,forms u hu⟩,cost⟩
  | succ q ih =>
    intro x start hx gLen paid len funds' len' bd count ready
    have gx : x < F (idx m n i) x := fast_grows paperSystem _ x (by omega)
    obtain ⟨front,ff,fb,forms,cost⟩ := prev gs ps (p++[q+1]) x start hx gLen paid len funds'
      (by simp; omega) (funds bd count) ready
    obtain ⟨back,bf,bb,shapes,big⟩ := ih (F (idx m n i) x) (start + front.length) (by omega)
      (by omega) (paid.mono gx.le) (by omega) (funds'.mono gx.le) (by omega) (fun d hd => (bd d hd).trans gx.le)
      (by omega) (by omega)
    refine ⟨front++back,(fits_append ..).mpr ⟨ff,bf⟩,?_,?_,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨fb,bb,?_⟩
      intro u hu v hv
      obtain ⟨j,lt,shape⟩ := shapes v hv
      exact separate hi lo lt (forms u hu) shape
    · intro u hu
      rcases List.mem_append.mp hu with hl|hr
      · exact ⟨q+1,by omega,forms u hl⟩
      · obtain ⟨d,hd,shape⟩ := shapes u hr
        exact ⟨d,by omega,shape⟩
    · rw [Function.iterate_succ_apply (F (idx m n i)) (q+1),List.length_append]
      omega


private theorem successor {m n i : ℕ} (ih : Builds hi lo m n i) :
    Builds hi lo m n (i+1) := by
  intro gs ps pre x start hx gLen allowed len paid len' bd ready
  obtain ⟨q,rfl⟩ : ∃ q, x = q+1 := ⟨x-1,by omega⟩
  obtain ⟨xs,fit,bad,forms,big⟩ := repeatSteps hi lo ih gs ps pre q
    (q+1) start hx gLen allowed len paid len' bd (by omega) ready
  refine ⟨xs,fit,bad,?_,?_⟩
  · intro u hu
    obtain ⟨d,_,a,ss,rs,w,la,ls,lr,rfl⟩ := forms u hu
    exact ⟨d::a,ss,rs,w,by simp [la],ls,lr,by simp⟩
  rw [step]
  unfold F
  rw [fast_succ]
  exact big

private theorem base : Builds hi lo 0 0 0 := by
  intro gs ps pre x start hx gLen allowed len paid len' bd ready
  have ok := allowed.snoc (g:=ps++[pre]) (by simp; omega) (paid.snoc (by omega) bd)
  have money := cover hi lo ok (by simp; omega) hx
  obtain ⟨xs,fit,bad,forms,big⟩ :=
    (store hi lo (gs++[ps++[pre]])).flexible [] (by omega) (by omega) (money.trans ready)
  refine ⟨xs,fit,bad,?_,?_⟩
  · intro u hu
    obtain ⟨w,h⟩ := forms u hu
    exact ⟨[],[],[],w,rfl,rfl,rfl,by simpa using h⟩
  norm_num only [Nat.cast_ofNat] at big
  simpa [idx,F] using (fuel hx).trans_lt big

private theorem nextTag {m n : ℕ} (ih : ∀ i, Builds hi lo m n i) :
    Builds hi lo m (n+1) 0 := by
  intro gs ps pre x start hx gLen allowed len paid len' bd ready
  obtain ⟨xs,fit,bad,forms,big⟩ := ih x gs (ps++[pre]) [] x start hx
    gLen allowed (by simp; omega) (paid.snoc (by omega) bd) (by simp) (by simp) ready
  rw [one]
  refine ⟨xs,fit,bad,?_,big⟩
  intro u hu
  obtain ⟨a,ss,rs,w,la,ls,lr,rfl⟩ := forms u hu
  exact ⟨[],a::ss,rs,w,rfl,by simp [ls],lr,by simp⟩

private theorem nextGroup {m : ℕ} (ih : ∀ n i, Builds hi lo m n i) :
    Builds hi lo (m+1) 0 0 := by
  intro gs ps pre x start hx gLen allowed len paid len' bd ready
  have ok := allowed.snoc (g:=ps++[pre]) (by simp; omega) (paid.snoc (by omega) bd)
  obtain ⟨xs,fit,bad,forms,big⟩ := ih x 0 (gs++[ps++[pre]]) [] [] x start hx
    (by simp; omega) ok (by simp) (by simp [PaidTags]) (by simp) (by simp) ready
  rw [two]
  refine ⟨xs,fit,bad,?_,big⟩
  intro u hu
  obtain ⟨a,ss,rs,w,la,ls,lr,rfl⟩ := forms u hu
  exact ⟨[],[],(a::ss)::rs,w,rfl,rfl,by simp [lr],by simp⟩

private theorem group {m : ℕ} (ih : Builds hi lo m 0 0) (n i : ℕ) :
    Builds hi lo m n i := by
  induction n generalizing i with
  | zero =>
    induction i with
    | zero => exact ih
    | succ _ prev => exact successor hi lo prev
  | succ n rec =>
    induction i with
    | zero => exact nextTag hi lo rec
    | succ _ prev => exact successor hi lo prev

theorem build (m n i : ℕ) : Builds hi lo m n i := by
  induction m generalizing n i with
  | zero => exact group hi lo (base hi lo) n i
  | succ m ih => exact group hi lo (nextGroup hi lo ih) n i

theorem cube {x start : ℕ} (h : 1000 ≤ x)
    (ready : FixedRegisters.coreCost hi lo + 1000*(x+10) ≤ start) :
    ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
      (∀ u∈xs, ∃ q, Clock q ∧ u=(carrier hi lo q).physical) ∧
      call x < xs.length := by
  obtain ⟨front,ok,fb,wide,paid⟩ := warm hi lo h ready
  obtain ⟨back,fit,bad,forms,big⟩ := build hi lo x 0 0 [] [] [] x _ h (by simp)
    (by simp [Allowed]) (by simp) (by simp [PaidTags]) (by simp) (by simp) paid
  refine ⟨front++back,(fits_append ..).mpr ⟨ok,fit⟩,?_,?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨fb,bad,?_⟩
    intro u hu v hv
    obtain ⟨p,_,arity,rfl⟩ := wide u hu
    obtain ⟨a,ss,rs,w,_,_,_,rfl⟩ := forms v hv
    intro e
    have := ((physical_carrier (safe _ _ _) e).2 rfl).root_degree (capLine _ _ _)
    omega
  · intro u hu
    rcases List.mem_append.mp hu with a|b
    · obtain ⟨p,c,_,eq⟩ := wide u a
      exact ⟨p,c,eq⟩
    obtain ⟨a,ss,rs,w,_,_,_,rfl⟩ := forms u b
    exact ⟨_,safe _ _ _,rfl⟩
  · rw [List.length_append,entry]
    have pay (y : ℕ) : y ≤ vault y := by
      unfold vault
      have := Nat.le_self_pow (by decide : 4 ≠ 0) y
      omega
    exact ((pay _).trans_lt big).trans_le (by omega)

#print axioms build
#print axioms cube
end TreeBounds.Cube
end
