import TreeThree.FanRegular
import TreeThree.FanCode

/-! Place every input child once, either in a high slot or in a list
slot assigned to a missing pattern. Empty slots carry no input cost. -/
namespace TreeThree.FanCut
open NativeComb (Mono)
open NativeBranches (Enters graft constructorLaw)
open scoped Classical

structure Served {m n : Nat} (p : Fin m → Mono) (f : Fin n → Mono) (r d : Nat)
    (R : Fin r → Option (Fin n)) (L : Fin d → Option (Fin m × Fin n)) : Prop where
  cover (i : Fin n) : (∃ a, R a = some i) ∨ (∃ b k, L b = some (k,i))
  uniqR {a b i} : R a = some i → R b = some i → a = b
  uniqL {a b k l i} : L a = some (k,i) → L b = some (l,i) → a = b
  disjoint {a b k i} : R a = some i → L b = some (k,i) → False
  miss {b k i} : L b = some (k,i) → ¬ Enters (p k) (f i)

variable {d j m n r : Nat} {p : Fin m → Mono} {f : Fin n → Mono}
    {R : Fin r → Option (Fin n)} {L : Fin d → Option (Fin m × Fin n)}

private theorem sumSlots (s : Fin r → Option (Fin n)) (g : Fin n → Nat) :
    (∑ a, (s a).elim 0 g) = ∑ i, ∑ a, if s a = some i then g i else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  cases s a with
  | none => simp
  | some i => simp

private theorem uniqueCost (s : Fin r → Option (Fin n)) (g : Fin n → Nat)
    {a : Fin r} {i : Fin n} (hit : s a = some i) (uniq : ∀ b, s b = some i → b = a) :
    (∑ b, if s b = some i then g i else 0) = g i := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · exact if_pos hit
  · exact fun b _ ne => if_neg (fun h => ne (uniq _ h))

theorem Served.cost (h : Served p f r d R L) (g : Fin n → Nat) :
    (∑ a, (R a).elim 0 g) + (∑ b, (L b).elim 0 (fun x => g x.2)) = ∑ i, g i := by
  let s (b) := (L b).map Prod.snd
  have strip (b) : (L b).elim 0 (fun x => g x.2) = (s b).elim 0 g := by
    unfold s
    cases L b <;> rfl
  have get {b i} (e : s b = some i) : ∃ k, L b = some (k,i) := by
    obtain ⟨⟨k,w⟩,eq,rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨k,eq⟩
  simp_rw [strip]
  rw [sumSlots,sumSlots,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases h.cover i with ⟨a,ha⟩ | ⟨b,k,hb⟩
  · rw [uniqueCost R g ha (fun _ e => h.uniqR e ha),Nat.add_eq_left]
    refine Finset.sum_eq_zero (fun b _ => if_neg ?_)
    intro e
    obtain ⟨_,hb⟩ := get e
    exact h.disjoint ha hb
  · have hit : s b = some i := by simp [s,hb]
    have uniq (c) (hc : s c = some i) : c = b := by
      obtain ⟨_,he⟩ := get hc
      exact h.uniqL he hb
    rw [uniqueCost s g hit uniq,Nat.add_eq_right]
    exact Finset.sum_eq_zero (fun _ _ => if_neg (fun e => h.disjoint e hb))

/-- Enumerate the elements of a finite set without repetition, padding to r slots. -/
private theorem padded (s : Finset (Fin n)) (le : s.card ≤ r) :
    ∃ A : Fin r → Option {i // i ∈ s}, (∀ i, ∃ a, A a = some i) ∧
      ∀ a b i, A a = some i → A b = some i → a = b := by
  let A (a : Fin r) := if h : a.val < s.card then
    some (s.equivFin.symm ⟨a.val,h⟩) else none
  refine ⟨A,?_,?_⟩
  · intro i
    refine ⟨Fin.castLE le (s.equivFin i),?_⟩
    simp [A]
  · intro a b i ha hb
    unfold A at ha hb
    split at ha <;> [skip; contradiction]
    split at hb <;> [skip; contradiction]
    exact Fin.ext (congrArg (@Fin.val s.card)
      (s.equivFin.symm.injective (Option.some.inj (ha.trans hb.symm))))

private theorem byCapacity (nd : n ≤ d)
    (room : (Finset.univ.filter (fun i => ∀ k, Enters (p k) (f i))).card ≤ r) :
    ∃ R L, Served p f r d R L := by
  let s := Finset.univ.filter (fun i => ∀ k, Enters (p k) (f i))
  obtain ⟨A,allA,oneA⟩ := padded s room
  obtain ⟨B,allB,oneB⟩ := padded sᶜ (r:=d) (by rw [Finset.card_compl,Fintype.card_fin]; omega)
  have fails (i : {i // i ∈ sᶜ}) : ∃ k, ¬ Enters (p k) (f i.val) := by
    apply not_forall.mp
    intro h
    exact Finset.mem_compl.mp i.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  let tag (i : {i // i ∈ sᶜ}) := (fails i).choose
  let R (a) := (A a).map Subtype.val
  let L (b) := (B b).map (fun i => (tag i,i.val))
  have readA {a i} (h : R a = some i) : ∃ x, A a = some x ∧ x.val = i :=
    Option.map_eq_some_iff.mp h
  have readB {b k i} (h : L b = some (k,i)) :
      ∃ x, B b = some x ∧ tag x = k ∧ x.val = i := by
    obtain ⟨x,hx,hki⟩ := Option.map_eq_some_iff.mp h
    exact ⟨x,hx,Prod.mk.inj hki⟩
  refine ⟨R,L,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases h : i ∈ s
    · obtain ⟨a,hx⟩ := allA ⟨i,h⟩
      exact .inl ⟨a,by simp [R,hx]⟩
    · let x : {i // i ∈ sᶜ} := ⟨i,Finset.mem_compl.mpr h⟩
      obtain ⟨b,hx⟩ := allB x
      exact .inr ⟨b,tag x,by simp [L,hx,x]⟩
  · intro a b i ha hb
    obtain ⟨x,hx,xi⟩ := readA ha
    obtain ⟨y,hy,yi⟩ := readA hb
    have eq : y = x := Subtype.ext (yi.trans xi.symm)
    exact oneA a b x hx (eq ▸ hy)
  · intro a b k l i ha hb
    obtain ⟨x,hx,_,xi⟩ := readB ha
    obtain ⟨y,hy,_,yi⟩ := readB hb
    have eq : y = x := Subtype.ext (yi.trans xi.symm)
    exact oneB a b x hx (eq ▸ hy)
  · intro a b k i ha hb
    obtain ⟨x,_,xi⟩ := readA ha
    obtain ⟨y,_,_,yi⟩ := readB hb
    exact Finset.mem_compl.mp y.property ((xi.trans yi.symm) ▸ x.property)
  · intro b k i hb
    obtain ⟨x,_,rfl,rfl⟩ := readB hb
    exact (fails x).choose_spec

theorem served (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d)
    (md : m ≤ d) (nd : n ≤ d) (full : m = d → n = d)
    (low : Low d (j-1) (graft 0 p)) (no : ¬ Enters (graft 0 p) (graft 0 f)) :
    ∃ R L, Served p f ((if m < d then d-1 else j-1)-1) d R L := by
  apply byCapacity nd
  split
  · exact regularSmall hd (by assumption) no
  · have h : m = d := by omega
    have e := full h
    subst m n
    exact regularFull hj le low no

theorem servedPlain (nd : n < d) :
    ∃ R, Served p f (d-1) d R (fun _ => none) := by
  let R (a : Fin (d-1)) : Option (Fin n) :=
    if h : a.val < n then some ⟨a.val,h⟩ else none
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · intro i
    exact .inl ⟨Fin.castLE (by omega : n ≤ d-1) i,by simp [R]⟩
  · intro a b i ha hb
    unfold R at ha hb
    split at ha <;> [skip; contradiction]
    split at hb <;> [skip; contradiction]
    exact Fin.ext (congrArg (@Fin.val n) (Option.some.inj (ha.trans hb.symm)))
  · intro a b k l i ha; contradiction
  · intro a b k i ha hb; contradiction
  · intro b k i hb; contradiction


/-- Recover a child injection from separate comparisons of high slots
and identically placed assignment slots. -/
theorem Served.align {n' : Nat} {g : Fin n' → Mono} {R' : Fin r → Option (Fin n')}
    {L' : Fin d → Option (Fin m × Fin n')} (h : Served p f r d R L)
    (h' : Served p g r d R' L') {q : Fin r → Fin r} (inj : Function.Injective q)
    (right : ∀ a i, R a = some i → ∃ b, R' (q a) = some b ∧ Enters (f i) (g b))
    (left : ∀ a k i, L a = some (k,i) → ∃ b, L' a = some (k,b) ∧ Enters (f i) (g b)) :
    Enters (graft 0 f) (graft 0 g) := by
  let matched (i : Fin n) (b : Fin n') :=
    (∃ a, R a = some i ∧ R' (q a) = some b) ∨
    (∃ a k, L a = some (k,i) ∧ L' a = some (k,b))
  have pick (i) : ∃ b, matched i b ∧ Enters (f i) (g b) := by
    rcases h.cover i with ⟨a,ha⟩|⟨a,k,ha⟩
    · obtain ⟨b,t,e⟩ := right a i ha
      exact ⟨b,.inl ⟨a,ha,t⟩,e⟩
    · obtain ⟨b,t,e⟩ := left a k i ha
      exact ⟨b,.inr ⟨a,k,ha,t⟩,e⟩
  have unique {i j b} (hi : matched i b) (hj : matched j b) : i = j := by
    rcases hi with ⟨a,x,y⟩|⟨a,k,x,y⟩ <;> rcases hj with ⟨c,u,v⟩|⟨c,l,u,v⟩
    · have eq := inj (h'.uniqR y v)
      subst c
      exact Option.some.inj (x.symm.trans u)
    · exact (h'.disjoint y v).elim
    · exact (h'.disjoint v y).elim
    · have eq := h'.uniqL y v
      subst c
      exact (Prod.mk.inj (Option.some.inj (x.symm.trans u))).2
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,fun i => (pick i).choose,?_,fun i => (pick i).choose_spec.2⟩
  intro i j eq
  change (pick i).choose = (pick j).choose at eq
  exact unique (pick i).choose_spec.1 (by rw [eq]; exact (pick j).choose_spec.1)

#print axioms Served.cost
#print axioms served
#print axioms servedPlain
#print axioms Served.align
end TreeThree.FanCut
