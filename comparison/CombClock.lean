import TreeBounds.VariableRun
import TreeBounds.MarkedForks

/-!
# A clock for F at ω + ω with the original linear starting cost

This file extends the pinned TreeBounds construction. It uses the supplied
finite digit schedules, order reflection for physical carriers, and arity-eight
initial block. The new block uses only arities at most three for its clock.

A binary comb stores a list of digits. The final fork forces an embedding
between equal-width combs to respect the digit positions. A ternary node
holds two copies of a tag and one data comb. Decreasing the tag frees the
data width for the next stage. This realizes x nested successor steps above
the diagonal finite level, with enough surplus to pay for every reset.

`doubleOmega` is a block theorem for fixed ordinal registers. A global TREE
lower bound additionally requires a fitting prefix and compatibility across
different register pairs.
-/
noncomputable section
namespace TreeBounds.CombClock
open Rose OrdinalTrees DigitClock DigitClock.FixedRegisters

def joint (d : ℕ) (u : T) : T := .node 0 2 ![bluePath d, u]

def code : List ℕ → T
  | [] => joint 0 (bluePath 0)
  | d :: w => joint d (code w)

theorem joint_mass (d : ℕ) (u : T) : (joint d u).mass = d + 2 + u.mass := by
  unfold joint
  rw [mass,Fin.sum_univ_two]
  change 1 + ((bluePath d).mass + u.mass) = _
  rw [path_mass]
  omega

theorem small {w : List ℕ} {n : ℕ} (bd : ∀ d∈w,d≤n) :
    (code w).mass ≤ 3+w.length*(n+2) := by
  induction w with
  | nil => simp [code,joint_mass]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.forall_mem_cons.mp bd
    have := ih hw
    rw [code,joint_mass,List.length_cons,Nat.succ_mul]
    omega

theorem cap {k : ℕ} (hk : 2 ≤ k) (w : List ℕ) : Capped k (code w) := by
  induction w with
  | nil =>
    refine ⟨hk,?_⟩
    intro i
    change Fin 2 at i
    fin_cases i <;> exact MarkedForks.path_cap 0 (by omega)
  | cons d w ih =>
    refine ⟨hk,?_⟩
    intro i
    change Fin 2 at i
    fin_cases i
    · exact MarkedForks.path_cap d (by omega)
    · exact ih

private theorem allBlue {c : Fin 3} (hc : c ≠ 0) (w : List ℕ) : ¬Home Eq (leaf c) (code w) := by
  have path (n : ℕ) : ¬Home Eq (leaf c) (bluePath n) := by
    induction n with
    | zero =>
      intro e
      cases e with
      | root h _ _ => exact hc h
      | dive i _ => exact Fin.elim0 i
    | succ n ih =>
      intro e
      cases e with
      | root h _ _ => exact hc h
      | dive i h => exact ih h
  induction w with
  | nil =>
    intro e
    cases e with
    | root h _ _ => exact hc h
    | dive i h =>
      change Fin 2 at i
      fin_cases i <;> exact path 0 h
  | cons d w ih =>
    intro e
    cases e with
    | root h _ _ => exact hc h
    | dive i h =>
      change Fin 2 at i
      fin_cases i
      · exact path d h
      · exact ih h

theorem clock (w) : Clock (code w) :=
  ⟨allBlue (by decide) w,cap (by decide) w,allBlue (by decide) w⟩

private theorem noPath (w : List ℕ) (n) : ¬Home Eq (code w) (bluePath n) := by
  intro e
  have d := e.root_degree (MarkedForks.path_cap n le_rfl)
  have eq : (code w).arity = 2 := by cases w <;> rfl
  omega

/-- A dive loses at least one fork on the target spine. At equal widths,
each path must therefore match its counterpart. -/
theorem reflect {u v} (e : Home Eq (code u) (code v)) :
    u.length ≤ v.length ∧ (u.length = v.length → List.Forall₂ (· ≤ ·) u v) := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => exact ⟨le_rfl,fun _ => .nil⟩
    | cons a u =>
      have le := e.mass_le
      have base : 3 ≤ (code u).mass := by
        clear e le
        induction u with
        | nil => simp [code,joint_mass]
        | cons _ _ hyp => rw [code,joint_mass]; omega
      rw [code,joint_mass,code,joint_mass,path_mass] at le
      omega
  | cons b v ih =>
    cases u with
    | nil => simp
    | cons a u =>
      cases e with
      | dive i h =>
        change Fin 2 at i
        fin_cases i
        · exact False.elim (noPath _ b h)
        · have h' := (ih h).1
          simp only [List.length_cons] at *
          omega
      | root _ f each =>
        change (Fin 2 ↪ Fin 2) at f
        have hi := each (1:Fin 2)
        have lo := each (0:Fin 2)
        change Home Eq (code u) ((![bluePath b, code v] : Fin 2 → T) (f 1)) at hi
        change Home Eq (bluePath a) ((![bluePath b, code v] : Fin 2 → T) (f 0)) at lo
        have f1 : f 1 = 1 := by
          by_cases hn : f 1 = 1
          · exact hn
          have hz : f 1 = 0 := by omega
          rw [hz] at hi
          exact False.elim (noPath u b hi)
        have f0 : f 0 = 0 := by
          have ne : f 0 ≠ f 1 := fun z => (by decide : (0:Fin 2) ≠ 1) (f.injective z)
          omega
        rw [f1] at hi
        rw [f0] at lo
        have le := (show Home Eq (bluePath a) (bluePath b) from lo).mass_le
        rw [path_mass,path_mass] at le
        obtain ⟨len,cmp⟩ := ih (u:=u) hi
        simp only [List.length_cons]
        exact ⟨by omega, fun h => .cons (by omega) (cmp (by omega))⟩

private theorem incompatible {u v} (h : Earlier u v) : ¬List.Forall₂ (· ≤ ·) u v := by
  intro p
  induction h with
  | nil => cases p
  | rel h => exact Nat.not_le.mpr h (List.forall₂_cons.mp p).1
  | cons _ ih => exact ih (List.forall₂_cons.mp p).2

private theorem width {k n ws} (paid : Paid k n ws) : ∀ w∈ws,w.length = k := by
  induction paid with
  | nil => simp
  | cons len _ _ ih => exact List.forall_mem_cons.mpr ⟨len,ih⟩

/-- The tag is duplicated so that unordered matching must preserve at least
one tag. Equal tags then cancel even when the data child changes places. -/
def box (p w : List ℕ) : T :=
  .node 0 3 fun i => if i.val = 1 then code w else code p

theorem box_mass (p w) : (box p w).mass = 1 + 2*(code p).mass + (code w).mass := by
  simp [box,mass,Fin.sum_univ_succ]
  omega

theorem boxCap (p w) {k : ℕ} (h : 3 ≤ k) : Capped k (box p w) := by
  refine ⟨h,fun i => ?_⟩
  dsimp only
  split <;> exact cap (by omega) _

theorem boxClock (p w) : Clock (box p w) := by
  have blue {c : Fin 3} (hc : c ≠ 0) : ¬ Home Eq (leaf c) (box p w) := by
    intro e
    cases e with
    | root h _ _ => exact hc h
    | dive i h =>
      change Home Eq (leaf c) (if i.val = 1 then code w else code p) at h
      split at h <;> exact allBlue hc _ h
  exact ⟨blue (by decide),boxCap _ _ (by decide),blue (by decide)⟩

theorem boxReflect {p q u v} (e : Home Eq (box p u) (box q v)) :
    Home Eq (code p) (code q) ∧ (p=q → Home Eq (code u) (code v)) := by
  cases e with
  | dive i h =>
    have hb : Capped 2 ((box q v).child i) := by
      change Capped 2 (if i.val = 1 then code v else code q)
      split <;> exact cap le_rfl _
    exact False.elim ((by decide : ¬ 3 ≤ 2) (h.root_degree hb))
  | root _ f each =>
    change (Fin 3 ↪ Fin 3) at f
    change ∀ i : Fin 3, Home Eq (if i.val = 1 then code u else code p)
      (if (f i).val = 1 then code v else code q) at each
    have h0 := each 0
    have h2 := each 2
    have h1 := each 1
    change Home Eq (code p) (if (f 0).val = 1 then code v else code q) at h0
    change Home Eq (code p) (if (f 2).val = 1 then code v else code q) at h2
    change Home Eq (code u) (if (f 1).val = 1 then code v else code q) at h1
    have n02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    have n12 : f 1 ≠ f 2 := f.injective.ne (by decide)
    have n01 : f 0 ≠ f 1 := f.injective.ne (by decide)
    constructor
    · by_cases h : (f 0).val = 1
      · rw [if_neg (show (f 2).val ≠ 1 by omega)] at h2
        exact h2
      · rwa [if_neg h] at h0
    · rintro rfl
      split at h1
      · exact h1
      · by_cases h : (f 0).val = 1
        · rw [if_pos h] at h0
          exact h1.trans h0
        · rw [if_pos (show (f 2).val = 1 by omega)] at h2
          exact h1.trans h2

variable (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3))

variable (p : List ℕ)

def tick (w : List ℕ) (i : ℕ) := (carrier hi lo (box p (i :: w))).physical

private theorem compareTick {u v : List ℕ} {i j} (len : u.length = v.length)
    (e : Embeds (tick hi lo p u i) (tick hi lo p v j)) :
    i ≤ j ∧ List.Forall₂ (· ≤ ·) u v := by
  have home := (physical_carrier (boxClock p (j::v)) e).2 rfl
  exact List.forall₂_cons.mp ((reflect ((boxReflect home).2 rfl)).2 (by simp [len]))

def strip (k : ℕ) (w : List ℕ) :=
  (List.range (2*k+4)).reverse.map (tick hi lo p w)

def runTrees (k : ℕ) (ws : List (List ℕ)) := ws.flatMap (strip hi lo p k)

theorem run_bad {k n ws} (paid : Paid k n ws) (desc : ws.Pairwise Earlier) :
    Bad (runTrees hi lo p k ws) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro w _
    apply List.pairwise_map.mpr
    have strictly : (List.range (2*k+4)).reverse.Pairwise (fun i j => j < i) :=
      List.pairwise_reverse.mpr List.pairwise_lt_range
    exact strictly.imp (fun lt e => Nat.not_le.mpr lt (compareTick hi lo p rfl e).1)
  · refine desc.imp_of_mem ?_
    intro a b ha hb earlier u hu v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    have eq := (width paid a ha).trans (width paid b hb).symm
    exact fun e => incompatible earlier (compareTick hi lo p eq e).2

@[simp] theorem strip_length (k w) : (strip hi lo p k w).length = 2*k+4 := by
  simp [strip]

theorem run_length (k ws) : (runTrees hi lo p k ws).length = (2*k+4)*ws.length := by
  induction ws with
  | nil => simp [runTrees]
  | cons w ws ih =>
    rw [show runTrees hi lo p k (w::ws) = strip hi lo p k w ++ runTrees hi lo p k ws by rfl,
      List.length_append,strip_length,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem uniform {s} {ts : List (Tree 3)} (bd : ∀ t∈ts, size t ≤ s) : FitsFrom s ts := by
  induction ts generalizing s with
  | nil => trivial
  | cons t ts ih =>
    rw [List.forall_mem_cons] at bd
    exact ⟨bd.1, ih (fun u hu => Nat.le_succ_of_le (bd.2 u hu))⟩

def budget (k n : ℕ) := coreCost hi lo + 2*(1+2*(code p).mass+3 + k*(n+2) + 2*k+6)

theorem run_fits {k n ws start} (paid : Paid k n ws) (ready : budget hi lo p k n ≤ start) :
    FitsFrom start (runTrees hi lo p k ws) := by
  induction paid generalizing start with
  | nil => trivial
  | @cons n w ws len bd _ ih =>
    apply (fits_append start (strip hi lo p k w) (runTrees hi lo p k ws)).mpr
    constructor
    · apply uniform
      intro t ht
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp ht
      have smalli := List.mem_range.mp (List.mem_reverse.mp mem)
      have cost := small bd
      rw [len] at cost
      apply (physical_size_le _).trans
      rw [FixedRegisters.carrier_mass,box_mass,code,joint_mass]
      unfold budget at ready
      omega
    · apply ih
      rw [strip_length]
      unfold budget at *
      rw [show n+1+2=n+2+1 by omega,Nat.mul_succ k (n+2)]
      omega

theorem flexible {k x start : ℕ} (pos : 0 < x) (hk : 1 ≤ k)
    (fit : budget hi lo p k x ≤ start) :
    ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
      (∀ u∈xs, ∃ w, u = (carrier hi lo (box p w)).physical) ∧
      F (k:O) x < xs.length := by
  obtain ⟨r⟩ := schedule k x
  refine ⟨runTrees hi lo p k r.names,run_fits hi lo p r.paid fit,run_bad hi lo p r.paid r.descending,?_,?_⟩
  · intro u hu
    obtain ⟨w,_,h⟩ := List.mem_flatMap.mp hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨_,rfl⟩
  · have dbl : F 1 x ≤ F (k:O) x := by simpa using finite_level_index pos hk
    rw [one_applied] at dbl
    rw [run_length]
    have end' := r.ends
    nlinarith

open scoped Ordinal

private theorem omegaSmall : (ω:O) < gamma := by
  have h : (1:O) < gamma := by simpa using gamma_limit.succ_lt gamma_pos
  have eq : (ω:O) ^ gamma = gamma := d_epsilon 1 zero_lt_one
  simpa [eq] using (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h

private theorem firstEntry (x : ℕ) : LowEntry x ω (x:O) := by
  simpa using (LowEntry.powerSucc (n:=x) 0 (by simpa using (Ordinal.one_lt_omega0 : (1:O)<ω)))

theorem omega_apply (x : ℕ) : F ω x = F (x:O) x := by
  have sel : Entry x ω (x:O) := Entry.low Ordinal.isLimit_omega0 omegaSmall (firstEntry x)
  unfold F
  rw [fast_limit paperSystem sel.isLimit,paper_agrees sel]

/-- Using width x+1 pays for the next block even with quadratic overhead. -/
theorem fuel {x : ℕ} (hx : 1000 ≤ x) :
    100*(F ω x)*(F ω x) ≤ F ((x+1 : ℕ):O) x := by
  rw [omega_apply]
  let y := F (x:O) x
  have yx : x < y := fast_grows paperSystem _ _ (by omega)
  have cost : 100*y ≤ 2^y := by
    have h : y-8 < 2^(y-8) := Nat.lt_two_pow_self
    rw [show 2^y = 2^(y-8)*2^8 by rw [←pow_add,Nat.sub_add_cancel (by omega)]]
    omega
  have up : F 2 y ≤ F (x:O) y := by
    simpa using finite_level_index (show 0 < y by omega) (show 2 ≤ x by omega)
  rw [two_applied] at up
  apply le_trans (b:=F (x:O) y)
  · exact (show 100*y*y ≤ y*2^y by nlinarith).trans up
  rw [Nat.cast_succ,← Order.succ_eq_add_one]
  unfold F
  rw [fast_succ]
  exact (iterate_mono_count (fast_grows paperSystem (x:O)) (show 0 < x by omega)).monotone
    (show 2 ≤ x by omega)

def shape (i : ℕ) (u : Tree 3) :=
  ∃ tail w : List ℕ, tail.length = i ∧ u = (carrier hi lo (box (p ++ tail) w)).physical

def Rich (i y start : ℕ) :=
  ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
    (∀ u∈xs, shape hi lo p i u) ∧ 100*y*y < xs.length

private theorem diff {q r a b : List ℕ} {i j : ℕ} (eq : a.length=b.length) (lt : j < i)
    (e : Embeds (carrier hi lo (box (p ++ i::a) q)).physical
        (carrier hi lo (box (p ++ j::b) r)).physical) : False := by
  have h := (boxReflect ((physical_carrier (boxClock _ _) e).2 rfl)).1
  have cmp := (reflect h).2 (by simp [eq])
  apply incompatible _ cmp
  clear h cmp e
  induction p with
  | nil => exact .rel lt
  | cons _ _ ih => exact .cons ih

def Builds (i : ℕ) (g : ℕ → ℕ) :=
  ∀ (pre : List ℕ) (x start : ℕ), 1000 ≤ x → pre.length+i ≤ x → (∀ d∈pre,d≤x) →
    FixedRegisters.coreCost hi lo + 100*x*x ≤ start → Rich hi lo pre i (g x) start

private theorem funds {x a : ℕ} (bd : ∀ d∈p,d≤x) (ha : a ≤ x) :
    ∀ d∈p++[a], d≤x := by
  intro d hd
  rcases List.mem_append.mp hd with h|h
  · exact bd d h
  · obtain rfl := List.mem_singleton.mp h
    exact ha

/-- Concatenate q+1 executions, appending one decreasing counter to the tag. -/
private theorem repeatSteps {i : ℕ} {g : ℕ → ℕ} (step : Builds hi lo i g)
    (grows : ∀ x, 0 < x → x < g x) (q : ℕ) :
    ∀ x start : ℕ, 1000 ≤ x → p.length+(i+1) ≤ x → (∀ d∈p,d≤x) → q ≤ x →
    FixedRegisters.coreCost hi lo + 100*x*x ≤ start →
    ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
      (∀ u∈xs, ∃ d < q+1, shape hi lo (p++[d]) i u) ∧
      100*(g^[q+1] x)*(g^[q+1] x) < xs.length := by
  induction q with
  | zero =>
    intro x start hx len bd _ ready
    obtain ⟨xs,fit,bad,forms,cost⟩ := step (p++[0]) x start hx
      (by simp; omega) (funds p bd (by omega)) ready
    exact ⟨xs,fit,bad,fun u hu => ⟨0,by decide,forms u hu⟩,cost⟩
  | succ q ih =>
    intro x start hx len bd count ready
    have gx := grows x (by omega)
    obtain ⟨front,ff,fb,forms,cost⟩ := step (p++[q+1]) x start hx
      (by simp; omega) (funds p bd (by omega)) ready
    obtain ⟨back,bf,bb,shapes,big⟩ := ih (g x) (start + front.length) (by omega)
      (by omega) (fun d hd => (bd d hd).trans gx.le) (by omega) (by omega)
    refine ⟨front++back,(fits_append ..).mpr ⟨ff,bf⟩,?_,?_,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨fb,bb,?_⟩
      intro u hu v hv
      obtain ⟨a,s,la,rfl⟩ := forms u hu
      obtain ⟨j,lt,b,t,lb,rfl⟩ := shapes v hv
      simp only [List.append_assoc,List.cons_append,List.nil_append]
      exact diff hi lo p (la.trans lb.symm) lt
    · intro u hu
      rcases List.mem_append.mp hu with hl|hr
      · exact ⟨q+1,by omega,forms u hl⟩
      · obtain ⟨d,hd,shape⟩ := shapes u hr
        exact ⟨d,by omega,shape⟩
    · rw [Function.iterate_succ_apply g (q+1),List.length_append]
      omega

theorem build (i : ℕ) : Builds hi lo i (F (ω + (i:O))) := by
  induction i with
  | zero =>
    intro pre x start hx len bd ready
    have enough : budget hi lo pre (x+1) x ≤ start := by
      have cap' := small bd
      unfold budget
      nlinarith
    obtain ⟨xs,fit,bad,forms,big⟩ :=
      flexible hi lo pre (by omega) (by omega) enough
    refine ⟨xs,fit,bad,?_,?_⟩
    · intro u hu
      obtain ⟨w,h⟩ := forms u hu
      exact ⟨[],w,rfl,by simpa using h⟩
    · simpa using (fuel hx).trans_lt big
  | succ i ih =>
    intro pre x start hx len bd ready
    obtain ⟨q,rfl⟩ : ∃ q, x = q+1 := ⟨x-1,by omega⟩
    obtain ⟨xs,fit,bad,forms,big⟩ := repeatSteps hi lo pre ih
      (fast_grows paperSystem _) q (q+1) start hx len bd (by omega) ready
    refine ⟨xs,fit,bad,?_,?_⟩
    · intro u hu
      obtain ⟨d,_,a,w,la,rfl⟩ := forms u hu
      exact ⟨d::a,w,by simp [la],by simp⟩
    · rw [Nat.cast_succ,←add_assoc,← Order.succ_eq_add_one]
      unfold F
      rw [fast_succ]
      exact big

theorem tall {x start : ℕ} (h : 1000 ≤ x)
    (fit : FixedRegisters.coreCost hi lo + 100*x*x ≤ start) :
    ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
      (∀ u∈xs, ∃ q, Clock q ∧ Capped 3 q ∧ u = (carrier hi lo q).physical) ∧
      F (ω + (x:O)) x < xs.length := by
  obtain ⟨xs,paid,bad,forms,big⟩ := build hi lo x [] x start h (by simp) (by simp) fit
  refine ⟨xs,paid,bad,?_,?_⟩
  · intro u hu
    obtain ⟨a,w,_,rfl⟩ := forms u hu
    exact ⟨_,boxClock _ _,boxCap _ _ le_rfl,rfl⟩
  · have gt : x < F (ω + (x:O)) x := fast_grows paperSystem _ _ (by omega)
    nlinarith

theorem finite_compare {i x : ℕ} (h : 0 < x) :
    F (x:O) x ≤ F (ω + (i:O)) x := by
  induction i with
  | zero => simp [omega_apply]
  | succ i ih =>
    rw [Nat.cast_succ,←add_assoc,← Order.succ_eq_add_one]
    exact ih.trans (successor_dominates paperSystem _ h)

theorem block {x start : ℕ} (h : 1000 ≤ x)
    (fit : FixedRegisters.coreCost hi lo + 100*x*x ≤ start) :
    ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
      (∀ u∈xs, ∃ q, Clock q ∧ u=(carrier hi lo q).physical) ∧ F (x:O) x < xs.length := by
  obtain ⟨xs,good,bad,all,big⟩ := tall hi lo h fit
  refine ⟨xs,good,bad,?_,(finite_compare (by omega)).trans_lt big⟩
  intro u hu
  obtain ⟨q,c,_,r⟩ := all u hu
  exact ⟨q,c,r⟩

/-- The arity-eight prefix finances the quadratic budget. Its clock cannot
embed into any later clock of maximum arity three. -/
theorem strong {x start : ℕ} (h : 1000 ≤ x)
    (ready : FixedRegisters.coreCost hi lo + 1000*(x+10) ≤ start) :
    ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
      (∀ u∈xs, ∃ q, Clock q ∧ u=(carrier hi lo q).physical) ∧ F (ω + (x:O)) x < xs.length := by
  obtain ⟨old⟩ := schedule 6 x
  let front := FixedRegisters.trees hi lo old.names
  have safe : FitsFrom start front :=
    FixedRegisters.all_fit (j:=0) hi lo h (by simpa using old.paid) (by simpa using ready)
  have wide : ∀ u∈front, ∃ q, Clock q ∧ q.arity = 8 ∧ u=(carrier hi lo q).physical := by
    intro u hu
    obtain ⟨w,hw,mem⟩ := List.mem_flatMap.mp hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    have len : (FixedRegisters.withTick w i).length = 8 := by
      simp [FixedRegisters.withTick,width old.paid w hw]
    exact ⟨_,octopus_clock len,len,rfl⟩
  have paid : FixedRegisters.coreCost hi lo + 100*x*x ≤ start + front.length := by
    have f2 : F 2 x ≤ F (6:O) x := by simpa using finite_level_index (show 0 < x by omega) (by decide : 2 ≤ 6)
    rw [two_applied] at f2
    have bound := old.ends
    norm_num only [Nat.cast_ofNat] at bound
    have pow : x < 2^x := Nat.lt_two_pow_self
    have paid' : x*x ≤ old.names.length := by nlinarith
    unfold front
    rw [FixedRegisters.all_length]
    nlinarith
  obtain ⟨back,fit,bad,slim,big⟩ := tall hi lo h paid
  refine ⟨front++back,(fits_append ..).mpr ⟨safe,fit⟩,?_,?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨FixedRegisters.all_bad hi lo old.paid old.descending,bad,?_⟩
    intro u hu v hv
    obtain ⟨p,_,arity,rfl⟩ := wide u hu
    obtain ⟨q,c,n,rfl⟩ := slim v hv
    intro e
    have := ((physical_carrier c e).2 rfl).root_degree n
    omega
  · intro u hu
    rcases List.mem_append.mp hu with a|b
    · obtain ⟨p,c,_,eq⟩ := wide u a
      exact ⟨p,c,eq⟩
    · obtain ⟨q,c,_,eq⟩ := slim u b
      exact ⟨q,c,eq⟩
  · rw [List.length_append]
    omega

theorem linear {x start : ℕ} (h : 1000 ≤ x)
    (ready : FixedRegisters.coreCost hi lo + 1000*(x+10) ≤ start) :
    ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
      (∀ u∈xs, ∃ q, Clock q ∧ u=(carrier hi lo q).physical) ∧ F (x:O) x < xs.length := by
  obtain ⟨xs,good,bad,all,big⟩ := strong hi lo h ready
  exact ⟨xs,good,bad,all,(finite_compare (by omega)).trans_lt big⟩

theorem doubleOmega_apply (x : ℕ) : F (ω + ω) x = F (ω + (x:O)) x := by
  have closed : Ordinal.Principal (·+·) gamma := by
    have eq : (ω:O) ^ gamma = gamma := d_epsilon 1 zero_lt_one
    simpa only [eq] using Ordinal.principal_add_omega0_opow gamma
  have step : Entry x (ω + ω) (ω + (x:O)) := by
    apply Entry.low (Ordinal.isLimit_add _ Ordinal.isLimit_omega0) (closed omegaSmall omegaSmall)
    simpa using LowEntry.sum (e:=1) (k:=1) zero_lt_one
      (by simpa using (Ordinal.isLimit_omega0 : Ordinal.IsLimit (ω:O)))
      (by simpa using firstEntry x : LowEntry x (ω ^ (1:O)) (x:O))
  unfold F
  rw [fast_limit paperSystem step.isLimit,paper_agrees step]

theorem doubleOmega {x start : ℕ} (h : 1000 ≤ x)
    (ready : FixedRegisters.coreCost hi lo + 1000*(x+10) ≤ start) :
    ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
      (∀ u∈xs, ∃ q, Clock q ∧ u=(carrier hi lo q).physical) ∧ F (ω + ω) x < xs.length := by
  rw [doubleOmega_apply]
  exact strong hi lo h ready

/-- The length target strictly exceeds even the diagonal finite level. -/
theorem strict_diagonal {x : ℕ} (h : 1 < x) : F (x:O) x < F (ω + ω) x := by
  rw [doubleOmega_apply,← omega_apply]
  have hx : 0 < x := by omega
  have mono : Monotone (fun i : ℕ => F (ω + (i:O)) x) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [Nat.cast_succ,←add_assoc,← Order.succ_eq_add_one]
    exact successor_dominates paperSystem _ hx
  apply lt_of_lt_of_le _ (mono h.le)
  change F ω x < F (ω + ((1:ℕ):O)) x
  rw [Nat.cast_one,← Order.succ_eq_add_one]
  unfold F
  rw [fast_succ]
  simpa using (iterate_mono_count (fast_grows paperSystem ω) hx) h

theorem strict_gain {x : ℕ} (h : 1000 ≤ x) : F (6:O) x < F (ω + ω) x := by
  have le : F (6:O) x ≤ F (x:O) x := by
    simpa using finite_level_index (show 0 < x by omega) (show 6 ≤ x by omega)
  exact le.trans_lt (strict_diagonal (by omega))

#print axioms block
#print axioms linear
#print axioms doubleOmega
#print axioms strict_gain
end TreeBounds.CombClock
