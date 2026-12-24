import Trim

/-! Every standard limit step above ω+3 at argument n≥3 stays at or
above ω+3. This lets us start a faster turn clock one S₃ call earlier. -/
noncomputable section
namespace TreeBounds.TrimSeed
open StandardTransfer Ordinal Function
open TreeThree.ClockMath (bisect adjacent)
open TreeThree.Bracket (score)
open Sharper (ticks ticksStep money)
open Trim (diag price)
open Standard (H hGood)
open scoped Ordinal

def anchor : O := ω+3

private theorem powLarge {x : O} (h : 1 < x) : anchor ≤ ω^x := by
  have two : ω+ω = (ω:O)*Order.succ (1:O) := by rw [Ordinal.mul_succ,mul_one]
  calc
    anchor ≤ ω + ω := add_le_add_left (by simpa using (nat_lt_omega0 3).le) _
    _ = (ω:O)*Order.succ (1:O) := two
    _ ≤ (ω:O)*ω := (isNormal_mul_right omega0_pos).strictMono.monotone
      (Order.succ_le_of_lt one_lt_omega0)
    _ = (ω:O)^Order.succ (1:O) := by rw [opow_succ,opow_one]
    _ ≤ ω^x := (isNormal_opow one_lt_omega0).strictMono.monotone (Order.succ_le_of_lt h)

private theorem epsLarge {x : O} (h : ω^x = x) : anchor ≤ x := by
  have p : 0 < x := (opow_pos x omega0_pos).trans_eq h
  have big : ω ≤ x := by
    simpa only [opow_one,h] using
      (isNormal_opow one_lt_omega0).strictMono.monotone (Order.one_le_iff_pos.mpr p)
  exact (powLarge (one_lt_omega0.trans_le big)).trans_eq h

private theorem live {a : O} (ha : 0 < a) {xs : List O} (m : a ∈ xs) (y : O) :
    anchor ≤ row xs base y := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    rcases (Ordinal.zero_le b).eq_or_lt with e|p
    · subst b
      simp only [row,column_zero]
      exact ih ((List.mem_cons.mp m).resolve_left ha.ne')
    · exact epsLarge (row_epsilon p y)

private theorem hLarge (p : List O) (b : O) (k : ℕ) {y : O} (hy : 0 < y) :
    anchor ≤ H p b k y ∨ H p b k y = ω^y := by
  cases k with
  | zero =>
    obtain ⟨as,h,_,eq⟩ := trim_row (p++[b]) base y
    change anchor ≤ row (p++[b]) base y ∨ row (p++[b]) base y = ω^y
    rw [←eq]
    rcases h with rfl|⟨a,as,rfl,ha⟩
    · exact .inr rfl
    · exact .inl (epsLarge (row_epsilon ha y))
  | succ k =>
    exact .inl (live hy (xs:=p++b::y::List.replicate k 0) (by simp) 0)

private theorem pivot (p : List O) {b : O} (hb : 0 < b) (k : ℕ) (y : O) :
    anchor ≤ H p b k y := by
  cases k with
  | zero => exact live hb (xs:=p++[b]) (by simp) y
  | succ k => exact live hb (xs:=p++b::y::List.replicate k 0) (by simp) 0

private theorem triple (p : List O) (b : O) (k : ℕ) (y : O) {n : ℕ} (hn : 3 ≤ n) :
    anchor ≤ (H p b k)^[n] y := by
  let h := H p b k
  have good := hGood p b k
  have one : 0 < h y := good.pos.trans_le (good.normal.strictMono.monotone (Ordinal.zero_le _))
  have two : ω ≤ h (h y) := by
    rcases hLarge p b k one with a|a
    · exact (le_add_right _ _ : (ω:O) ≤ anchor).trans a
    · exact (show ω ≤ (ω:O)^(h y) by simpa only [opow_one] using
        (isNormal_opow one_lt_omega0).strictMono.monotone (Order.one_le_iff_pos.mpr one)).trans_eq a.symm
  have three : anchor ≤ h (h (h y)) := by
    rcases hLarge p b k (omega0_pos.trans_le two) with a|a
    · exact a
    · exact (powLarge (one_lt_omega0.trans_le two)).trans_eq a.symm
  have inc : Monotone (fun i : ℕ => h^[i] y) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [iterate_succ_apply']
    exact good.normal.le_apply
  exact three.trans (inc hn)

/-- Uniform no-skip bound at small arguments. -/
theorem barrier {a t : O} {n : ℕ} (hn : 3 ≤ n) (ha : anchor < a)
    (s : Standard.Entry n a t) : anchor ≤ t := by
  have gn : (3:O) ≤ (n:O) := by exact_mod_cast hn
  have pn : 1 < (n:O) := lt_of_lt_of_le (by norm_num : (1:O) < 3) gn
  cases s with
  | @sum e k t hk recu =>
    have high : ω ≤ (ω:O)^e*k := (omega0_le_of_isLimit recu.isLimit).trans
      (Ordinal.le_mul_left _ hk)
    exact (add_le_add_right high _).trans (add_le_add_left (gn.trans recu.finite_le) _)
  | powerSucc a _ =>
    rcases (Ordinal.zero_le a).eq_or_lt with eq|p
    · subst a
      simp at ha
      exact False.elim (not_le_of_gt ha (le_add_right _ _))
    · have high : ω ≤ (ω:O)^a := by
        simpa only [opow_one] using
          (isNormal_opow one_lt_omega0).strictMono.monotone (Order.one_le_iff_pos.mpr p)
      have low : (ω:O)+3 ≤ ω+ω := add_le_add_left (by simpa using (nat_lt_omega0 3).le) _
      exact low.trans ((show (ω:O)+ω ≤ ω^a*Order.succ (1:O) by
        rw [Ordinal.mul_succ,mul_one]
        exact add_le_add high high).trans
          ((isNormal_mul_right (opow_pos _ omega0_pos)).strictMono.monotone (Order.succ_le_of_lt pn)))
  | powerLimit _ _ recu => exact powLarge (pn.trans_le recu.finite_le)
  | succZero p b k _ => exact triple p b k _ hn
  | succSucc p b k c _ => exact triple p b k _ hn
  | finalLimit p hb k _ _ _ =>
    exact live hb (xs:=Standard.indices p _ k) (by simp [Standard.indices]) _
  | limitZero p _ k _ recu => exact pivot p (pn.bot_lt.trans_le recu.finite_le) k _
  | limitSucc p _ k c _ recu => exact pivot p (pn.bot_lt.trans_le recu.finite_le) k _
  | firstMark =>
    cases n with
    | zero => omega
    | succ n => exact epsLarge (d_epsilon n zero_lt_one)
  | laterMark j =>
    cases n with
    | zero => omega
    | succ n => exact epsLarge (d_epsilon n (Order.lt_succ _).bot_lt)

/-- At argument three no larger finite offset can replace 3 in the
uniform barrier. The standard step from ω+ω lands exactly on ω+3. -/
theorem sharp : Standard.Entry 3 (ω+ω) anchor ∧
    ∀ m : ℕ, 3 < m → anchor < ω+(m:O) ∧ ω+(m:O) < ω+ω := by
  constructor
  · have h := Standard.Entry.powerSucc (n:=3) 0 (by simpa using one_lt_omega0)
    simpa [anchor] using Standard.Entry.sum (k:=1) zero_lt_one h
  · intro m hm
    have big : (3:O) < (m:O) := by exact_mod_cast hm
    exact ⟨(isNormal_add_right ω).strictMono big,
      (isNormal_add_right ω).strictMono (nat_lt_omega0 m)⟩

theorem reach {a : O} {n : ℕ} (hn : 3 ≤ n) (lo : S 0 < a) (hi : a ≤ S 4) :
    Standard.F anchor n ≤ Standard.F a n := by
  have small : anchor ≤ a := (epsLarge (epsilon_S 0)).trans lo.le
  apply compare_reaches (s:=Standard.system) (by omega : 0 < n)
  exact reaches_of_no_skip small fun _ ha bound lim =>
    barrier hn ha (Standard.system_entry lim (bound.trans hi) _)

def K (x : ℕ) := diag^[x] x
def R (x : ℕ) := K^[x] x
def tally (i : ℕ) := K^[i+1] 8192
def charge (i : ℕ) := price (tally i)

theorem kGrow (x : ℕ) (p : 0 < x) : x < K x :=
  (iterate_mono_count Trim.grow p) (by omega : 0 < x)

theorem rGrow (x : ℕ) (p : 0 < x) : x < R x :=
  (iterate_mono_count kGrow p) (by omega : 0 < x)

theorem diagMono : Monotone diag := by
  intro x y h
  rcases (Nat.eq_zero_or_pos y) with hy|hy
  · obtain rfl : x = y := by omega
    exact le_rfl
  · exact (finite_level_input x h).trans (finite_level_index hy h)

theorem kMono : StrictMono K := by
  intro x y h
  exact ((diagMono.iterate x) h.le).trans_lt
    (iterate_mono_count Trim.grow (by omega : 0 < y) h)

theorem idOmega : Standard.F ω = diag := by
  funext n
  have e : Standard.Entry n ω (n:O) := by
    simpa using Standard.Entry.powerSucc (n:=n) 0 (by simpa using one_lt_omega0)
  rw [Standard.F_entry e (omega_lt_S 4).le,Standard.finite_level_eq]
  rfl

theorem anchorEq (x : ℕ) : Standard.F anchor x = R^[x] x := by
  have a : anchor = Order.succ (Order.succ (Order.succ ω)) := by
    unfold anchor
    rw [Order.succ_eq_add_one,Order.succ_eq_add_one,Order.succ_eq_add_one,add_assoc,add_assoc]
    norm_num
  have k : Standard.F (Order.succ ω) = K := by
    funext n
    rw [Standard.F_succ,idOmega]
    rfl
  have r : Standard.F (Order.succ (Order.succ ω)) = R := by
    funext n
    rw [Standard.F_succ,k]
    rfl
  rw [a,Standard.F_succ,r]

theorem four {x : ℕ} (hx : 3 ≤ x) : K^[4] x ≤ Standard.F anchor x := by
  have p : 0 < x := by omega
  have a : K^[3] x ≤ R x := (iterate_mono_count kGrow p).monotone hx
  have t := rGrow _ p
  have b : K (R x) ≤ R (R x) :=
    (iterate_mono_count kGrow (p.trans t)).monotone (by omega : 1 ≤ R x)
  rw [anchorEq,show 4=3+1 from rfl,iterate_succ_apply']
  exact (kMono.monotone a).trans (b.trans
    ((iterate_mono_count rGrow p).monotone (by omega : 2 ≤ x)))

theorem double {u x : ℕ} (hx : 8192 ≤ x) (lt : u < x) : price u ≤ K (K x) := by
  have p : 0 < x := by omega
  have big := kGrow x p
  have a : Trim.J u ≤ K x :=
    ((diagMono.iterate (u+1)) hx).trans ((iterate_mono_count Trim.grow p).monotone lt)
  have b : budget (Trim.J u) ≤ diag (diag (K x)) := by
    have d := Trim.grow _ (p.trans big)
    have lt : budget (Trim.J u) ≤ budget (K x) := Compact.budgetMono a
    have arg : max 8192 (K x+32) ≤ diag (K x) := by
      have twice : F 1 (K x) ≤ diag (K x) := by
        simpa [diag] using finite_level_index (p.trans big) (by omega : 1 ≤ K x)
      rw [one_applied] at twice
      omega
    have hi : budget (K x) ≤ diag (diag (K x)) :=
      (finite_level_input 7 arg).trans
        (finite_level_index (p.trans (big.trans d)) (by omega : 7 ≤ diag (K x)))
    exact lt.trans hi
  exact b.trans
    ((iterate_mono_count Trim.grow (p.trans big)).monotone (by omega : 2 ≤ K x))

theorem triplePay {i x : ℕ} (hx : 8192 ≤ x) (lt : i < x) :
    price (K i) ≤ K^[3] x :=
  double (x:=K x) (hx.trans (kGrow _ (by omega : 0 < x)).le) (kMono lt)

theorem seed : charge 0 ≤ ticks 1 := by
  have three : 8193 ≤ diag 3 := by
    change 8193 ≤ F 3 3
    rw [ResidualBudget.third]
    have a : F 2 (F 2 3) ≤ (F 2)^[3] 3 :=
      (iterate_mono_count (fast_grows paperSystem 2) (by decide : 0<3)).monotone
        (by decide : 2 ≤ 3)
    exact le_trans (by rw [two_applied 3, two_applied]; decide) a
  have big : 8193 ≤ K 3 := three.trans
    ((iterate_mono_count Trim.grow (by decide : 0 < 3)).monotone (by decide : 1 ≤ 3))
  have cost := triplePay (x:=K 3) (by omega) (show 8192 < K 3 by omega)
  have a := four (by decide : 3 ≤ 3)
  rw [show 4=3+1 from rfl,iterate_succ_apply] at a
  rw [charge,tally,show (0:ℕ)+1=1 from rfl,iterate_one,ticksStep]
  exact cost.trans (a.trans
    (reach (by decide : 3 ≤ 3) (S_strict (by decide : 0 < 3)) (S_strict.monotone (by decide))))

theorem tallyBase (i : ℕ) : 8192+(i+1) ≤ tally i :=
  iterate_grows kGrow (by decide : 0 < 8192) (i+1)

theorem tallyMono : StrictMono tally := fun _ _ h =>
  iterate_mono_count kGrow (by decide : 0 < 8192) (Nat.add_lt_add_right h 1)

theorem chargeMono : Monotone charge := Trim.priceMono.comp tallyMono.monotone

theorem cash {i x : ℕ} (pay : charge i ≤ x) : max 8192 (tally i+32) < x :=
  (G_covers (tally i)).trans_le ((money _).trans (Trim.original pay))

theorem original {i x : ℕ} (pay : charge i ≤ x) : budget i ≤ x :=
  (Compact.budgetMono (by have := tallyBase i; omega : i ≤ tally i)).trans (Trim.original pay)

theorem next {i x : ℕ} {a : O} (paid : charge i ≤ x) (lo : S 0 < a)
    (hi : a ≤ S 4) : charge (i+1) ≤ Standard.F a x := by
  have big := cash paid
  have p : 0 < x := by omega
  have h := triplePay (i:=tally i) (x:=x) (by omega) (by omega)
  have inc := (iterate_mono_count kGrow p).monotone (by decide : 3 ≤ 4)
  rw [charge,tally,iterate_succ_apply']
  exact h.trans (inc.trans ((four (by omega)).trans (reach (by omega) lo hi)))

/-- Low-block induction with a stronger postcondition. Its final call
pays the next move as well. The lower bound on a is needed at length zero. -/
theorem prepaid {i x d : ℕ} {a : O} (seg : LowRun i a d) (cash : charge i ≤ x)
    (lo : S 0 < a) (hi : a ≤ S 4) :
    charge (i+d+1) ≤ Standard.F a x := by
  induction seg generalizing x with
  | nil => exact next cash lo hi
  | @cons i a b d low drop name _ ih =>
    have upper := ((Order.lt_succ b).trans drop).le.trans hi
    have funds := next cash low upper
    have run := ih funds low upper
    have big := (G_covers i).trans_le ((money i).trans (original cash))
    have access := Sharper.descend drop.le hi name (original cash)
    rw [show i+(d+1)+1=i+1+d+1 by omega]
    exact run.trans (low_block_payment _ (by omega) access)

theorem initial {k i : ℕ} (tr : InitialSegments k i) :
    charge i ≤ ticks (1+k) := by
  induction tr with
  | start => exact seed
  | more _ seg ih =>
    rw [← Nat.add_assoc, ticksStep]
    exact prepaid seg ih (S_strict (by decide)) (S_strict.monotone (by decide))

def threshold := ticks 3
def turn := bisect charge threshold 0 (threshold+1)
def width := G turn
def limit := budget turn
def cut := M index width

theorem edge : charge turn ≤ threshold ∧ threshold < charge (turn+1) := by
  have a := seed.trans (Sharper.ticksMono.monotone (by decide : 1 ≤ 3))
  have b : threshold < charge (threshold+1) := by
    by_contra! bad
    have big := cash bad
    have low := tallyBase (threshold+1)
    omega
  exact adjacent chargeMono a b

theorem turnGap : tally turn ≤ Trim.turn := by
  have small : threshold ≤ Sharper.threshold :=
    Sharper.ticksMono.monotone (by decide : 3 ≤ 4)
  by_contra! h
  exact (not_le_of_gt Trim.edge.2) ((Trim.priceMono h).trans (edge.1.trans small))

theorem strength (i : ℕ) : budget i + 4 ≤ tally i := by
  have d : ∀ x : ℕ, 0 < x → diag x ≤ K x := fun x p =>
    (iterate_mono_count Trim.grow p).monotone (show 1 ≤ x from p)
  have h (n : ℕ) : diag^[n] 8192 ≤ K^[n] 8192 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      have lo := Trim.base n
      exact (d _ (by omega)).trans (kMono.monotone ih)
  exact (Trim.strong i).trans (h (i+1))

theorem affordable {k i : ℕ} (tr : InitialSegments k i) (count : k ≤ 2) :
    i ≤ turn ∧ budget i ≤ limit ∧ G i ≤ width := by
  have paid := (initial tr).trans (Sharper.ticksMono.monotone (by omega : 1+k ≤ 3))
  have lo : i ≤ turn := le_of_not_gt fun h => (not_le_of_gt edge.2) ((chargeMono h).trans paid)
  exact ⟨lo,Compact.budgetMono lo,finite_level_input 6 (max_le_max le_rfl (Nat.add_le_add_right lo 32))⟩

theorem large : max 8192 (turn+32) < width := G_covers _
theorem cheap : width ≤ limit := Sharper.money _
theorem tiny : accessCost (width+4) ≤ limit := Sharper.overhead _
theorem space : width+4 ≤ Trim.width := by
  have a := cheap
  have b : limit + 4 ≤ Trim.turn := (strength _).trans turnGap
  have c := Trim.large
  omega

theorem strictLimit : limit < Trim.limit := by
  have b : limit + 4 ≤ Trim.turn := (strength _).trans turnGap
  have c := Trim.large.trans_le Trim.cheap
  omega

private theorem lim : IsLimit index := isLimit_add _ (S_limit 0)
theorem smaller : cut < index := M_lt lim.pos _

private theorem below {u : ℕ} {b : O} {n : ℕ} (small : b < index)
    (name : SpellsForest n [b]) (len : n ≤ u) : b ≤ M index u :=
  Finset.le_sup (f:=id) (s:=((values u).filter (· < index)))
    (Finset.mem_filter.mpr ⟨(mem_values _ _).2 (name.weaken len), small⟩)

theorem lower : S 3 ≤ cut := by
  have h : S 3 < index := by
    simpa [index] using (isNormal_add_right (S 3)).strictMono (S_pos 0)
  exact below (u:=width) h (atom_spells (by simp [atoms])) (by have := large; omega)

theorem steps : Order.succ (Order.succ cut) ≤ Trim.cut := by
  have name := max_spells index (show 0<width by have := large; omega)
  exact below (lim.succ_lt (lim.succ_lt smaller)) name.successor.successor space

theorem strictCut : cut < Trim.cut :=
  (Order.lt_succ cut).trans ((Order.lt_succ _).trans_le steps)

theorem trace {n x : ℕ} {a : O} (cert : UpperTrace n)
    (ha : cut ≤ a) (small : a ≤ index) (hx : limit ≤ x) :
    n < Standard.F a x := by
  have big := large.trans_le (cheap.trans hx)
  have hi := Standard.F_grows a (by omega : 0 < x)
  cases cert with
  | early h => omega
  | @highFinish p k i d hp hk tr seg =>
    have hit := (affordable (InitialSegments.more tr seg) (by omega)).1
    omega
  | @smallFinish p k i m h hp hk tr hh name seg =>
    obtain ⟨prior,paid,sz⟩ := affordable tr hk
    have access := Sharper.descend ((below (J_small hh) name sz).trans ha)
      (small.trans endpoint_lt_four.le) name (paid.trans hx)
    have tail := (payHigh Sharper.estimates seg hh (paid.trans hx)).trans_le
      (compare_reaches (by omega) access)
    change x+m < Standard.F a x at tail
    omega

theorem family {a : O} {x : ℕ} (ha : cut ≤ a) (small : a ≤ index)
    (hx : limit ≤ x) : FriedmanOrderBridge.TREE 3 < Standard.F a x := by
  rw [← Linked.colours]
  exact trace (PhysicalUpper.trace_of_play _ (TREE_spec 3).1) ha small hx

theorem second {x : ℕ} (hx : limit ≤ x) {b : O}
    (hb : Order.succ (Order.succ cut) ≤ b) (top : b ≤ index) :
    Standard.F (Order.succ (Order.succ cut)) x ≤ Standard.F b x := by
  have name := max_spells index (show 0 < width by have := large; omega)
  have raw := name.successor.successor
  exact Standard.Access.compare_form (top.trans endpoint_lt_four.le)
    (Grade.forest_grade (by decide : 2≤2) raw _ (.head _))
    ((raw_threshold _).trans (tiny.trans hx)) hb

theorem covers {y : ℕ} (big : 10 ≤ y) : score y ≤ Standard.F cut y := by
  have small : (y:O) ≤ cut := ((nat_lt_omega0 _).trans (omega_lt_S 3)).le.trans lower
  have h := Standard.finite_level_bound (by omega : 0<y) small (smaller.le.trans endpoint_lt_four.le)
  rw [Standard.finite_level_eq] at h
  exact (ScoreCost.diagonal big).trans h

theorem many {y : ℕ} (big : 10 ≤ y) (n : ℕ) :
    score^[n] y ≤ (Standard.F cut)^[n] y := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    have lo := iterate_grows (fast_grows Standard.system cut) (by omega : 0<y) n
    exact (TreeThree.Bracket.mono ih).trans (covers (by change y+n ≤ (Standard.F cut)^[n] y at lo; omega))

theorem gap {x : ℕ} (hx : limit ≤ x) {b : O}
    (hb : Order.succ (Order.succ cut) ≤ b) (top : b ≤ index) :
    score^[Standard.F cut x] (Standard.F cut x) < Standard.F b x := by
  have ge := large.trans_le (cheap.trans hx)
  have p : 0 < x := by omega
  have grow := Standard.F_grows cut p
  have enough : Standard.F cut x ≤ Standard.F (Order.succ cut) x := successor_dominates _ _ p
  have counts := iterate_mono_count (fast_grows Standard.system cut) (p.trans grow)
  exact ((many (by omega) _).trans (counts.monotone enough)).trans_lt
    ((Sharper.gain (a:=cut) (by omega : 2 ≤ x)).trans_le (second hx hb top))

/-- A finite minimum of explicit numerical estimates, with no game search. -/
def values : Finset ℕ :=
  (Finset.Icc limit (Standard.F cut limit)).image (Standard.F cut)

theorem start : Standard.F cut limit ∈ values := by
  have h := large.trans_le cheap
  exact Finset.mem_image.mpr ⟨limit, Finset.mem_Icc.mpr
    ⟨le_rfl,(Standard.F_grows cut (by omega : 0 < limit)).le⟩, rfl⟩

def ceiling := values.min' ⟨_,start⟩ - 1

theorem tight : FriedmanOrderBridge.TREE 3 ≤ ceiling := by
  have h := Finset.min'_mem values ⟨_, start⟩
  obtain ⟨x,hx,e⟩ := Finset.mem_image.mp h
  exact Nat.le_sub_one_of_lt ((family le_rfl smaller.le (Finset.mem_Icc.mp hx).1).trans_eq e)

theorem universal {x : ℕ} (hx : limit ≤ x) : ceiling ≤ Standard.F cut x - 1 := by
  apply Nat.sub_le_sub_right
  by_cases h : x ≤ Standard.F cut limit
  · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x,Finset.mem_Icc.mpr ⟨hx,h⟩,rfl⟩)
  · have t := large.trans_le (cheap.trans hx)
    exact (Finset.min'_le _ _ start).trans
      ((le_of_not_ge h).trans (Standard.F_grows cut (by omega : 0 < x)).le)

theorem reduction : score^[ceiling] ceiling ≤ Trim.ceiling := by
  have h := Finset.min'_mem Trim.values ⟨_, Trim.start⟩
  obtain ⟨x,hx,e⟩ := Finset.mem_image.mp h
  have px := strictLimit.le.trans (Finset.mem_Icc.mp hx).1
  have u := (universal px).trans (Nat.sub_le _ _)
  exact Nat.le_sub_one_of_lt (((Refined.monotone u).trans_lt
    (gap px steps Trim.smaller.le)).trans_eq e)

/-- Both gaps persist after minimizing over the input. -/
theorem twice : Refined.lift (Refined.lift ceiling) ≤ Compact.ceiling :=
  (Refined.monotone reduction).trans Trim.reduction

theorem strictCeiling : ceiling < Trim.ceiling := by
  apply lt_of_lt_of_le _ reduction
  apply Refined.grow
  obtain ⟨x,hx,e⟩ := Finset.mem_image.mp (Finset.min'_mem values ⟨_,start⟩)
  have big := large.trans_le (cheap.trans (Finset.mem_Icc.mp hx).1)
  have high := Standard.F_grows cut (by omega : 0 < x)
  unfold ceiling
  omega

#print axioms barrier
#print axioms sharp
#print axioms reach
#print axioms seed
#print axioms turnGap
#print axioms strictLimit
#print axioms strictCut
#print axioms tight
#print axioms universal
#print axioms reduction
#print axioms twice
#print axioms strictCeiling
end TreeBounds.TrimSeed
end
