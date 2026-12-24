import CombClock

/-!
# Nested tags for a fixed-register clock

A ternary spine of arbitrary depth carries one binary tag at each step.
An embedding that skips a ternary vertex cannot preserve depth. At equal
depths its middle child is forced, and the binary tags compare in order.
Their digit widths may vary when an earlier tag decreases.
-/
noncomputable section
namespace TreeBounds.NestedClock
open Rose OrdinalTrees DigitClock CombClock
open scoped Ordinal

abbrev Tags := List (List ℕ)

def frame (p : List ℕ) (r : T) : T :=
  .node 0 3 fun i => if i.val = 1 then r else code p

def pile : Tags → List ℕ → T
  | [], w => box [] w
  | a::ps, w => frame a (pile ps w)

theorem ternary (ps w) : (pile ps w).arity = 3 := by cases ps <;> rfl

theorem capPile (ps w) {k : ℕ} (h : 3 ≤ k) : Capped k (pile ps w) := by
  induction ps with
  | nil => exact boxCap _ _ h
  | cons a _ ih =>
    refine ⟨h,fun i => ?_⟩
    dsimp only
    split
    · exact ih
    · exact cap (by omega) _

theorem clockPile (ps w) : Clock (pile ps w) := by
  induction ps with
  | nil => exact boxClock _ _
  | cons a ps ih =>
    have hc := clock a
    refine ⟨?_,capPile _ _ (by decide),?_⟩
    · intro h
      cases h with
      | root l _ _ => exact (by decide : (1:Fin 3) ≠ 0) l
      | dive i h =>
        change Home Eq _ (if i.val=1 then pile ps w else code a) at h
        split at h
        · exact ih.1 h
        · exact hc.1 h
    · intro h
      cases h with
      | root l _ _ => exact (by decide : (2:Fin 3) ≠ 0) l
      | dive i h =>
        change Home Eq _ (if i.val=1 then pile ps w else code a) at h
        split at h
        · exact ih.2.2 h
        · exact hc.2.2 h

private theorem noBinary {ps w p} (h : Home Eq (pile ps w) (code p)) : False := by
  have d := h.root_degree (cap le_rfl p)
  rw [ternary] at d
  omega

def Matches (p q : List ℕ) := Home Eq (code p) (code q)

theorem pileReflect {ps qs u v} (e : Home Eq (pile ps u) (pile qs v)) :
    ps.length ≤ qs.length ∧ (ps.length = qs.length →
      List.Forall₂ Matches ps qs ∧ Matches u v) := by
  induction qs generalizing ps with
  | nil =>
    cases ps with
    | nil => exact ⟨le_rfl,fun _ => ⟨.nil,(boxReflect e).2 rfl⟩⟩
    | cons a ps =>
      exfalso
      cases e with
      | dive i h =>
        change Home Eq (pile (a::ps) u) (if i.val=1 then code v else code []) at h
        split at h <;> exact noBinary h
      | root _ f each =>
        have h := each (1:Fin 3)
        change Home Eq (pile ps u) (if (f (1:Fin 3)).val=1 then code v else code []) at h
        split at h <;> exact noBinary h
  | cons b qs ih =>
    cases ps with
    | nil => simp
    | cons a ps =>
      cases e with
      | dive i h =>
        change Home Eq (pile (a::ps) u) (if i.val=1 then pile qs v else code b) at h
        split at h
        · have le := (ih h).1
          simp only [List.length_cons] at *
          omega
        · exact False.elim (noBinary h)
      | root _ f each =>
        change (Fin 3 ↪ Fin 3) at f
        have mid := each (1:Fin 3)
        have tag := each (0:Fin 3)
        change Home Eq (pile ps u) (if (f 1).val=1 then pile qs v else code b) at mid
        change Home Eq (code a) (if (f 0).val=1 then pile qs v else code b) at tag
        split at mid
        · have ne : f 0 ≠ f 1 := f.injective.ne (by decide)
          rw [if_neg (by omega : (f 0).val ≠ 1)] at tag
          obtain ⟨le,match'⟩ := ih mid
          simp only [List.length_cons]
          refine ⟨by omega,fun eq => ?_⟩
          obtain ⟨full,last⟩ := match' (by omega)
          exact ⟨.cons tag full,last⟩
        · exact False.elim (noBinary mid)

def overhead : Tags → ℕ
  | [] => 7
  | a::ps => 1+2*(code a).mass+overhead ps

theorem pileMass (ps w) : (pile ps w).mass = overhead ps + (code w).mass := by
  induction ps with
  | nil => simp [pile,box_mass,overhead,code,joint_mass]
  | cons a ps ih =>
    rw [pile,overhead]
    simp [frame,mass,Fin.sum_univ_succ,ih]
    omega


/-- An assignment of a tree to each pile. This interface lets a later
construction add another marker around an entire clock. -/
structure Output where
  tree : Tags → List ℕ → Tree 3
  price : ℕ
  sizeBound : ∀ ps w, size (tree ps w) ≤ price + 2*(overhead ps + (code w).mass)
  compare : ∀ {ps qs a b}, ps.length = qs.length →
    Embeds (tree ps a) (tree qs b) → List.Forall₂ Matches ps qs ∧ Matches a b

def registered (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) : Output where
  tree ps w := (carrier hi lo (pile ps w)).physical
  price := FixedRegisters.coreCost hi lo
  sizeBound ps w := by
    apply (physical_size_le _).trans
    rw [FixedRegisters.carrier_mass,pileMass]
  compare eq e := (pileReflect ((physical_carrier (clockPile _ _) e).2 rfl)).2 eq

private theorem incompatible {a b} (earlier : Earlier a b)
    (cmp : List.Forall₂ (· ≤ ·) a b) : False := by
  induction earlier with
  | nil => cases cmp
  | rel lt => exact (Nat.not_le.mpr lt) (List.forall₂_cons.mp cmp).1
  | cons _ ih => exact ih (List.forall₂_cons.mp cmp).2

private theorem width {k n ws} (paid : Paid k n ws) : ∀ w∈ws,w.length=k := by
  induction paid with
  | nil => simp
  | cons len _ _ ih => exact List.forall_mem_cons.mpr ⟨len,ih⟩

namespace Output

variable (out : Output) (ps : Tags)

def face (w : List ℕ) (i : ℕ) := out.tree ps (i::w)

def row (k : ℕ) (w : List ℕ) :=
  (List.range (2*k+4)).reverse.map (out.face ps w)

def display (k : ℕ) (ws : Tags) := ws.flatMap (out.row ps k)

private theorem faceCmp {u v : List ℕ} {i j} (len : u.length = v.length)
    (e : Embeds (out.face ps u i) (out.face ps v j)) :
    i ≤ j ∧ List.Forall₂ (· ≤ ·) u v :=
  List.forall₂_cons.mp ((reflect (out.compare rfl e).2).2 (by simp [len]))

theorem bad {k n ws} (paid : Paid k n ws) (desc : ws.Pairwise Earlier) :
    Bad (out.display ps k ws) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro w _
    apply List.pairwise_map.mpr
    have strictly : (List.range (2*k+4)).reverse.Pairwise (fun i j => j < i) :=
      List.pairwise_reverse.mpr List.pairwise_lt_range
    exact strictly.imp (fun lt e => Nat.not_le.mpr lt (out.faceCmp ps rfl e).1)
  · refine desc.imp_of_mem ?_
    intro a b ha hb earlier u hu v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    exact fun e => incompatible earlier
      (out.faceCmp ps ((width paid a ha).trans (width paid b hb).symm) e).2

@[simp] theorem row_length (k w) : (out.row ps k w).length = 2*k+4 := by
  simp [row]

theorem length (k ws) : (out.display ps k ws).length = (2*k+4)*ws.length := by
  induction ws with
  | nil => simp [display]
  | cons w ws ih =>
    change (out.row ps k w ++ out.display ps k ws).length = _
    rw [List.length_append,row_length,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem uniform {s} {ts : List (Tree 3)} (bd : ∀ t∈ts,size t ≤ s) : FitsFrom s ts := by
  induction ts generalizing s with
  | nil => trivial
  | cons t ts ih =>
    rw [List.forall_mem_cons] at bd
    exact ⟨bd.1, ih (fun u hu => Nat.le_succ_of_le (bd.2 u hu))⟩

def budget (k n : ℕ) := out.price + 2*(overhead ps + 3 + k*(n+2) + 2*k+6)

theorem fits {k n ws start} (paid : Paid k n ws) (ready : out.budget ps k n ≤ start) :
    FitsFrom start (out.display ps k ws) := by
  induction paid generalizing start with
  | nil => trivial
  | @cons n w ws len bd _ ih =>
    apply (fits_append start (out.row ps k w) (out.display ps k ws)).mpr
    constructor
    · apply uniform
      intro t ht
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp ht
      have smalli := List.mem_range.mp (List.mem_reverse.mp mem)
      have cost := small bd
      rw [len] at cost
      apply (out.sizeBound _ _).trans
      rw [code,joint_mass]
      unfold budget at ready
      omega
    · apply ih
      rw [row_length]
      unfold budget at *
      rw [show n+1+2=n+2+1 by omega,Nat.mul_succ k (n+2)]
      omega

theorem flexible {k x start : ℕ} (pos : 0 < x) (hk : 1 ≤ k)
    (fit : out.budget ps k x ≤ start) :
    ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
      (∀ u∈xs, ∃ w, u = out.tree ps w) ∧ F (k:O) x < xs.length := by
  obtain ⟨r⟩ := schedule k x
  refine ⟨out.display ps k r.names,out.fits ps r.paid fit,out.bad ps r.paid r.descending,?_,?_⟩
  · intro u hu
    obtain ⟨w,_,h⟩ := List.mem_flatMap.mp hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨_,rfl⟩
  · have dbl : F 1 x ≤ F (k:O) x := by simpa using finite_level_index pos hk
    rw [one_applied] at dbl
    rw [length]
    have end' := r.ends
    nlinarith

end Output

/-- A cubic reserve pays for x tags, each with x digits of magnitude x. -/
def reserve (x : ℕ) := 100*x*x*x

private theorem power {y : ℕ} (h : 32 ≤ y) : 100*y*y ≤ 2^y := by
  induction y, h using Nat.le_induction with
  | base => norm_num
  | succ y h ih =>
    rw [pow_succ]
    nlinarith

theorem fuel {x : ℕ} (hx : 1000 ≤ x) :
    reserve (F ω x) ≤ F ((x+1 : ℕ):O) x := by
  rw [omega_apply]
  let y := F (x:O) x
  have grow : x < y := fast_grows paperSystem _ _ (by omega)
  have up : F 2 y ≤ F (x:O) y := by
    simpa using finite_level_index (show 0 < y by omega) (show 2 ≤ x by omega)
  rw [two_applied] at up
  apply le_trans (b:=F (x:O) y)
  · have bound := Nat.mul_le_mul_right y (power (show 32 ≤ y by omega))
    exact (show reserve y ≤ y*2^y by unfold reserve; rwa [Nat.mul_comm y]) |>.trans up
  rw [Nat.cast_succ,← Order.succ_eq_add_one]
  unfold F
  rw [fast_succ]
  exact (iterate_mono_count (fast_grows paperSystem (x:O)) (show 0 < x by omega)).monotone
    (show 2 ≤ x by omega)

def PaidTags (ps : Tags) (x : ℕ) :=
  ∀ p∈ps, p.length ≤ x ∧ ∀ d∈p,d≤x

theorem PaidTags.mono {ps x y} (paid : PaidTags ps x) (le : x ≤ y) : PaidTags ps y :=
  fun a ha => ⟨(paid a ha).1.trans le,fun d hd => ((paid a ha).2 d hd).trans le⟩

theorem PaidTags.snoc {ps x a} (paid : PaidTags ps x) (len : a.length ≤ x) (bd : ∀ d∈a,d≤x) :
    PaidTags (ps++[a]) x := by
  intro p hp
  rcases List.mem_append.mp hp with old|new
  · exact paid p old
  · obtain rfl := List.mem_singleton.mp new
    exact ⟨len,bd⟩

theorem PaidTags.cost {ps x} (paid : PaidTags ps x) :
    overhead ps ≤ 7 + ps.length * (1 + 2*(3 + x*(x+2))) := by
  induction ps with
  | nil => simp [overhead]
  | cons a ps ih =>
    obtain ⟨len,bd⟩ := paid a (.head _)
    have c := (small bd).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)
    have t := ih (fun p hp => paid p (.tail _ hp))
    rw [overhead,List.length_cons,Nat.succ_mul ps.length]
    omega

theorem Output.cover (out : Output) {ps x} (paid : PaidTags ps x) (len : ps.length ≤ x+1)
    (hx : 1000 ≤ x) : out.budget ps (x+1) x ≤ out.price + reserve x := by
  have c := paid.cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)
  unfold Output.budget reserve
  nlinarith only [c,hx,Nat.mul_le_mul_right x hx,Nat.mul_le_mul_right (x*x) hx]

open Ordinal

private theorem omegaSmall : (ω:O) < gamma := by
  have h : (1:O) < gamma := by simpa using gamma_limit.succ_lt gamma_pos
  have eq : (ω:O) ^ gamma = gamma := d_epsilon 1 zero_lt_one
  simpa [eq] using (isNormal_opow one_lt_omega0).strictMono h

private theorem closed : Principal (·+·) gamma := by
  have eq : (ω:O) ^ gamma = gamma := d_epsilon 1 zero_lt_one
  simpa only [eq] using principal_add_omega0_opow gamma

private theorem finiteSmall (n : ℕ) : (ω:O)*(n:O) < gamma := by
  induction n with
  | zero => simpa using gamma_pos
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one]; exact closed ih omegaSmall

def level (n i : ℕ) : O := ω * ((n+1:ℕ):O) + (i:O)

theorem reset (n x : ℕ) : F (level (n+1) 0) x = F (level n x) x := by
  have lt := finiteSmall (n+1)
  have single : LowEntry x ω (x:O) := by
    simpa using (LowEntry.powerSucc (n:=x) 0 (by simpa using (one_lt_omega0 : (1:O)<ω)))
  have sel : Entry x (ω*((n+1:ℕ):O)+ω) (level n x) := by
    apply Entry.low (isLimit_add _ isLimit_omega0) (closed lt omegaSmall)
    have pos : 0 < ((n+1:ℕ):O) := by simp
    simpa [level] using LowEntry.sum (e:=1) pos
      (by simpa using (isLimit_omega0 : IsLimit (ω:O)))
      (by simpa using single : LowEntry x (ω ^ (1:O)) (x:O))
  have eq : level (n+1) 0 = ω*((n+1:ℕ):O)+ω := by
    unfold level
    rw [Nat.cast_succ,mul_add,mul_one,Nat.cast_zero,add_zero]
  unfold F
  rw [eq,fast_limit paperSystem sel.isLimit,paper_agrees sel]

theorem squareEntry (x : ℕ) : F ((ω:O) ^ (2:O)) x = F (ω*(x:O)) x := by
  have lt : (ω:O)^(2:O) < gamma := by
    have eq : (ω:O) ^ gamma = gamma := d_epsilon 1 zero_lt_one
    have h : (2:O) < gamma := by
      exact lt_trans (by simpa using (nat_lt_omega0 2 : ((2:ℕ):O) < ω)) omegaSmall
    simpa [eq] using (isNormal_opow one_lt_omega0).strictMono h
  have red : (2:O) < ω^(2:O) := by
    have h : (ω:O) < ω^(2:O) := by
      simpa using (isNormal_opow one_lt_omega0).strictMono (show (1:O)<2 by norm_num)
    exact lt_trans (by simpa using (nat_lt_omega0 2 : ((2:ℕ):O) < ω)) h
  have sel : Entry x ((ω:O)^(2:O)) (ω*(x:O)) := by
    apply Entry.low (isLimit_opow_left isLimit_omega0 (by norm_num)) lt
    have eq : Order.succ (1:O) = 2 := by rw [Order.succ_eq_add_one]; norm_num
    simpa only [eq,opow_one] using (LowEntry.powerSucc (n:=x) 1 (by rwa [eq]))
  unfold F
  rw [fast_limit paperSystem sel.isLimit,paper_agrees sel]

private theorem skip {ps qs : Tags} (pre : Tags)
    (h : List.Forall₂ Matches (pre ++ ps) (pre ++ qs)) : List.Forall₂ Matches ps qs := by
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

namespace Output

variable (out : Output)

/-- The fixed outer tags are followed by the current tag and n inner tags.
The latter may have completely different widths after a reset. -/
def Shape (ps : Tags) (p : List ℕ) (n i : ℕ) (u : Tree 3) :=
  ∃ (a : List ℕ) (ss : Tags) (w : List ℕ), a.length = i ∧ ss.length = n ∧
      u = out.tree (ps ++ (p ++ a)::ss) w

theorem separate {n i k j : ℕ} {ps p u v} (lt : j < k)
    (left : out.Shape ps (p++[k]) n i u) (right : out.Shape ps (p++[j]) n i v) :
    ¬ Embeds u v := by
  intro e
  obtain ⟨a,ss,w,la,ls,rfl⟩ := left
  obtain ⟨b,ts,z,lb,lt',rfl⟩ := right
  have all := (out.compare (by simp [ls,lt']) e).1
  have cmp := (List.forall₂_cons.mp (skip ps all)).1
  simp only [List.append_assoc,List.cons_append,List.nil_append] at cmp
  exact excluded lt ((reflect cmp).2 (by simp [la,lb]))

def Rich (ps : Tags) (p : List ℕ) (n i y start : ℕ) :=
  ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
    (∀ u∈xs, out.Shape ps p n i u) ∧ reserve y < xs.length

def Builds (n i : ℕ) (g : ℕ → ℕ) :=
  ∀ (ps : Tags) (p : List ℕ) (x start : ℕ), 1000 ≤ x → ps.length+n ≤ x →
    PaidTags ps x → p.length+i ≤ x → (∀ d∈p,d≤x) →
    out.price + reserve x ≤ start → out.Rich ps p n i (g x) start

private theorem repeatSteps {n i : ℕ} {g : ℕ → ℕ} (step : out.Builds n i g)
    (grows : ∀ x, 0 < x → x < g x) (ps : Tags) (p : List ℕ) (q : ℕ) :
    ∀ x start : ℕ, 1000 ≤ x → ps.length+n ≤ x → PaidTags ps x → p.length+(i+1) ≤ x →
    (∀ d∈p,d≤x) → q ≤ x → out.price + reserve x ≤ start →
    ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
      (∀ u∈xs, ∃ d < q+1, out.Shape ps (p++[d]) n i u) ∧
      reserve (g^[q+1] x) < xs.length := by
  induction q with
  | zero =>
    intro x start hx len funds' len' bd _ ready
    obtain ⟨xs,fit,bad,forms,cost⟩ := step ps (p++[0]) x start hx len funds'
      (by simp; omega) (funds bd (by omega)) ready
    exact ⟨xs,fit,bad,fun u hu => ⟨0,by decide,forms u hu⟩,cost⟩
  | succ q ih =>
    intro x start hx len funds' len' bd count ready
    have gx := grows x (by omega)
    obtain ⟨front,ff,fb,forms,cost⟩ := step ps (p++[q+1]) x start hx len funds'
      (by simp; omega) (funds bd count) ready
    obtain ⟨back,bf,bb,shapes,big⟩ := ih (g x) (start + front.length) (by omega)
      (by omega) (funds'.mono gx.le) (by omega) (fun d hd => (bd d hd).trans gx.le)
      (by omega) (by omega)
    refine ⟨front++back,(fits_append ..).mpr ⟨ff,bf⟩,?_,?_,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨fb,bb,?_⟩
      intro u hu v hv
      obtain ⟨j,lt,shape⟩ := shapes v hv
      exact out.separate lt (forms u hu) shape
    · intro u hu
      rcases List.mem_append.mp hu with hl|hr
      · exact ⟨q+1,by omega,forms u hl⟩
      · obtain ⟨d,hd,shape⟩ := shapes u hr
        exact ⟨d,by omega,shape⟩
    · rw [Function.iterate_succ_apply g (q+1),List.length_append]
      omega

private theorem successor {n i : ℕ} (ih : out.Builds n i (F (level n i))) :
    out.Builds n (i+1) (F (level n (i+1))) := by
  intro ps pre x start hx len paid len' bd ready
  obtain ⟨q,rfl⟩ : ∃ q, x = q+1 := ⟨x-1,by omega⟩
  obtain ⟨xs,fit,bad,forms,big⟩ := out.repeatSteps ih
    (fast_grows paperSystem _) ps pre q (q+1) start hx len paid len' bd (by omega) ready
  refine ⟨xs,fit,bad,?_,?_⟩
  · intro u hu
    obtain ⟨d,_,a,ss,w,la,ls,rfl⟩ := forms u hu
    exact ⟨d::a,ss,w,by simp [la],ls,by simp⟩
  · have eq : level n (i+1) = Order.succ (level n i) := by
      unfold level
      rw [Nat.cast_succ i,←add_assoc,Order.succ_eq_add_one]
    rw [eq]
    unfold F
    rw [fast_succ]
    exact big

private theorem base : out.Builds 0 0 (F (level 0 0)) := by
  intro ps pre x start hx len paid len' bd ready
  have bank := out.cover (paid.snoc (a:=pre) (by omega) bd) (by simp; omega) hx
  obtain ⟨xs,fit,bad,forms,big⟩ := out.flexible (ps ++ [pre]) (by omega) (by omega) (bank.trans ready)
  refine ⟨xs,fit,bad,?_,?_⟩
  · intro u hu
    obtain ⟨w,h⟩ := forms u hu
    exact ⟨[],[],w,rfl,rfl,by simpa using h⟩
  · simpa [level] using (NestedClock.fuel hx).trans_lt big

private theorem limit {n : ℕ} (ih : ∀ i, out.Builds n i (F (level n i))) :
    out.Builds (n+1) 0 (F (level (n+1) 0)) := by
  intro ps pre x start hx len paid len' bd ready
  obtain ⟨xs,fit,bad,forms,big⟩ := ih x (ps++[pre]) [] x start hx
    (by simp; omega) (paid.snoc (by omega) bd) (by simp) (by simp) ready
  rw [reset]
  refine ⟨xs,fit,bad,?_,big⟩
  intro u hu
  obtain ⟨a,ss,w,la,ls,rfl⟩ := forms u hu
  exact ⟨[],a::ss,w,rfl,by simp [ls],by simp⟩

theorem build (n i : ℕ) : out.Builds n i (F (level n i)) := by
  induction n generalizing i with
  | zero =>
    induction i with
    | zero => exact out.base
    | succ _ prev => exact out.successor prev
  | succ n ih =>
    induction i with
    | zero => exact out.limit ih
    | succ _ prev => exact out.successor prev

theorem square {x start : ℕ} (hx : 1000 ≤ x) (ready : out.price + reserve x ≤ start) :
    ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
      (∀ u∈xs, ∃ ps w, ps.length = x ∧ u = out.tree ps w) ∧
      reserve (F ((ω:O) ^ (2:O)) x) < xs.length := by
  obtain ⟨n,rfl⟩ : ∃ n, x = n+1 := ⟨x-1,by omega⟩
  obtain ⟨xs,fit,bad,forms,big⟩ := out.build n 0 [] [] (n+1) start hx
    (by simp) (by simp [PaidTags]) (by simp) (by simp) ready
  refine ⟨xs,fit,bad,?_,?_⟩
  · intro u hu
    obtain ⟨a,ss,w,la,ls,rfl⟩ := forms u hu
    exact ⟨_,w,by simp [ls],rfl⟩
  · rw [squareEntry]
    simpa only [level,Nat.cast_zero,add_zero] using big

end Output

theorem strict_reset {x : ℕ} (hx : 1 < x) (n : ℕ) :
    F (level n 0) x < F (level (n+1) 0) x := by
  rw [reset]
  have pos : 0 < x := by omega
  have next (i : ℕ) : level n (i+1) = Order.succ (level n i) := by
    unfold level
    rw [Nat.cast_succ i,←add_assoc,Order.succ_eq_add_one]
  have mono : Monotone (fun i => F (level n i) x) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [next]
    exact successor_dominates paperSystem _ pos
  apply lt_of_lt_of_le _ (mono hx.le)
  change F (level n 0) x < F (level n (0+1)) x
  rw [next]
  unfold F
  rw [fast_succ]
  simpa using (iterate_mono_count (fast_grows paperSystem (level n 0)) pos) hx

theorem strict_gain {x : ℕ} (hx : 3 ≤ x) :
    F (ω + ω) x < F ((ω:O) ^ (2:O)) x := by
  rw [squareEntry]
  have mono : StrictMono (fun n => F (level n 0) x) :=
    strictMono_nat_of_lt_succ (strict_reset (by omega))
  have hi : level (x-1) 0 = ω*(x:O) := by
    rw [level,Nat.sub_add_cancel (by omega),Nat.cast_zero,add_zero]
  have lo : level 1 0 = ω + ω := by
    rw [level,Nat.cast_succ,mul_add,Nat.cast_one,mul_one,Nat.cast_zero,add_zero]
  rw [←hi,←lo]
  exact mono (show 1 < x-1 by omega)

/-- The arity-eight starting sequence has enough length to pay a cubic
reserve. Every later clock has arity at most three at every vertex. -/
theorem warm (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) {x start : ℕ} (h : 1000 ≤ x)
    (ready : FixedRegisters.coreCost hi lo + 1000*(x+10) ≤ start) :
    ∃ front : List (Tree 3), FitsFrom start front ∧ Bad front ∧
      (∀ u∈front, ∃ q, Clock q ∧ q.arity = 8 ∧ u=(carrier hi lo q).physical) ∧
      FixedRegisters.coreCost hi lo + reserve x ≤ start + front.length := by
  obtain ⟨old⟩ := schedule 6 x
  let front := FixedRegisters.trees hi lo old.names
  have safe : FitsFrom start front :=
    FixedRegisters.all_fit (j:=0) hi lo h (by simpa using old.paid) (by simpa using ready)
  refine ⟨front,safe,FixedRegisters.all_bad hi lo old.paid old.descending,?_,?_⟩
  · intro u hu
    obtain ⟨w,hw,mem⟩ := List.mem_flatMap.mp hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    have len : (FixedRegisters.withTick w i).length = 8 := by
      simp [FixedRegisters.withTick,width old.paid w hw]
    exact ⟨_,octopus_clock len,len,rfl⟩
  · have f2 : F 2 x ≤ F (6:O) x := by simpa using finite_level_index (show 0 < x by omega) (by decide : 2 ≤ 6)
    rw [two_applied] at f2
    have bound := old.ends
    norm_num only [Nat.cast_ofNat] at bound
    unfold front reserve
    rw [FixedRegisters.all_length]
    have g := Nat.mul_le_mul_right x (power (show 32 ≤ x by omega))
    nlinarith

theorem square (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) {x start : ℕ} (h : 1000 ≤ x)
    (ready : FixedRegisters.coreCost hi lo + 1000*(x+10) ≤ start) :
    ∃ xs : List (Tree 3), FitsFrom start xs ∧ Bad xs ∧
      (∀ u∈xs, ∃ q, Clock q ∧ u=(carrier hi lo q).physical) ∧
      F ((ω:O) ^ (2:O)) x < xs.length := by
  obtain ⟨front,safe,fb,wide,paid⟩ := warm hi lo h ready
  obtain ⟨back,fit,bad,slim,big⟩ := (registered hi lo).square h paid
  refine ⟨front++back,(fits_append ..).mpr ⟨safe,fit⟩,?_,?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨fb,bad,?_⟩
    intro u hu v hv
    obtain ⟨p,_,arity,rfl⟩ := wide u hu
    obtain ⟨ps,w,_,rfl⟩ := slim v hv
    intro e
    have := ((physical_carrier (clockPile ps w) e).2 rfl).root_degree (capPile _ _ le_rfl)
    omega
  · intro u hu
    rcases List.mem_append.mp hu with a|b
    · obtain ⟨p,c,_,eq⟩ := wide u a
      exact ⟨p,c,eq⟩
    · obtain ⟨ps,w,_,rfl⟩ := slim u b
      exact ⟨_,clockPile ps w,rfl⟩
  · rw [List.length_append]
    let y := F ((ω:O) ^ (2:O)) x
    have grow : x < y := fast_grows paperSystem _ _ (by omega)
    have pay : y ≤ reserve y := by
      unfold reserve
      nlinarith [Nat.mul_le_mul_right y (show 1 ≤ y*y by nlinarith)]
    exact (pay.trans_lt big).trans_le (by omega)

#print axioms square
#print axioms strict_gain
end TreeBounds.NestedClock
