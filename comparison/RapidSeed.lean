import TrimSeed

/-! The structural level ω+3 pays an iteration of R at every move,
including the seed. The threshold remains three calls at S₃. -/
noncomputable section
namespace TreeBounds.RapidSeed
open StandardTransfer Ordinal Function
open TreeThree.ClockMath (bisect adjacent)
open TreeThree.Bracket (score)
open Sharper (ticks ticksStep money)
open Trim (diag price)
open TrimSeed (K R kGrow rGrow kMono anchor anchorEq reach)
open scoped Ordinal

def tally (i : ℕ) := R^[i+1] 8192
def charge (i : ℕ) := price (tally i)

theorem rMono : StrictMono R := by
  intro x y h
  exact ((kMono.monotone.iterate x) h.le).trans_lt
    (iterate_mono_count kGrow (by omega : 0 < y) h)

/-- One R call more than covers the price of any smaller argument. -/
theorem pay {u x : ℕ} (hx : 8192 ≤ x) (lt : u < x) : price u ≤ R x :=
  (TrimSeed.double hx lt).trans
    ((iterate_mono_count kGrow (by omega : 0 < x)).monotone (by omega : 2 ≤ x))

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

  have first : 8192 < R 3 := lt_of_lt_of_le (by omega : 8192 < K 3)
    ((iterate_mono_count kGrow (by decide : 0 < 3)).monotone (by decide : 1 ≤ 3))
  have second := rGrow (R 3) (by omega)
  have cost := pay (by omega : 8192 ≤ R (R 3)) (rMono first)
  rw [charge,tally,show (0:ℕ)+1=1 from rfl,iterate_one,ticksStep]
  apply le_trans _ (reach (by decide : 3 ≤ 3) (S_strict (by decide : 0 < 3))
    (S_strict.monotone (by decide)))
  rw [anchorEq]
  exact cost

theorem tallyBase (i : ℕ) : 8192+(i+1) ≤ tally i :=
  iterate_grows rGrow (by decide : 0 < 8192) (i+1)

theorem tallyMono : StrictMono tally := fun _ _ h =>
  iterate_mono_count rGrow (by decide : 0 < 8192) (Nat.add_lt_add_right h 1)

theorem chargeMono : Monotone charge := Trim.priceMono.comp tallyMono.monotone

theorem cash {i x : ℕ} (pay : charge i ≤ x) : max 8192 (tally i+32) < x :=
  (G_covers (tally i)).trans_le ((money _).trans (Trim.original pay))

theorem original {i x : ℕ} (pay : charge i ≤ x) : budget i ≤ x :=
  (Compact.budgetMono (by have := tallyBase i; omega : i ≤ tally i)).trans (Trim.original pay)

theorem next {i x : ℕ} {a : O} (paid : charge i ≤ x) (lo : S 0 < a)
    (hi : a ≤ S 4) : charge (i+1) ≤ Standard.F a x := by
  have big := cash paid
  have p : 0 < x := by omega
  have high := rGrow x p
  have h := pay (by omega : 8192 ≤ R x) (rMono (by omega : tally i < x))
  rw [charge,tally,iterate_succ_apply']
  apply le_trans _ (reach (by omega : 3 ≤ x) lo hi)
  rw [anchorEq]
  exact h.trans ((iterate_mono_count rGrow p).monotone (by omega : 2 ≤ x))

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

theorem turnPos : 1 ≤ turn := by
  have h : charge 1 ≤ ticks 2 := by
    rw [show 2 = 1 + 1 from rfl, ticksStep]
    exact next seed (S_strict (by decide)) (S_strict.monotone (by decide))
  exact le_of_not_gt fun lt => (not_le_of_gt edge.2) ((chargeMono lt).trans
    (h.trans (Sharper.ticksMono.monotone (by decide : 2 ≤ 3))))

/-- The count must exceed the old tally strictly to allow the final call. -/
theorem saved (i : ℕ) (hi : 1 ≤ i) : TrimSeed.tally i < R^[i] 8192 := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero =>
      rw [TrimSeed.tally, Nat.zero_add, iterate_one, R]
      exact (iterate_mono_count kGrow (by decide : 0 < 8192))
        (by decide : 2 < 8192)
    | succ i =>
      have lt := ih (by omega)
      have base := TrimSeed.tallyBase (i+1)
      have p : 0 < R^[i+1] 8192 := by omega
      rw [TrimSeed.tally, iterate_succ_apply', iterate_succ_apply' R (i+1)]
      exact (kMono lt).trans_le ((iterate_mono_count kGrow p).monotone p)

theorem strength (i : ℕ) (hi : 1 ≤ i) :
    TrimSeed.tally (budget i + 4) ≤ tally i := by
  have count := (TrimSeed.strength i).trans_lt (saved i hi)
  have base : 8192 ≤ R^[i] 8192 :=
    (iterate_mono_count rGrow (by decide : 0 < 8192)).monotone (Nat.zero_le i)
  rw [tally,iterate_succ_apply']
  exact ((kMono.monotone.iterate (budget i+4+1)) base).trans
    ((iterate_mono_count kGrow (by omega : 0 < R^[i] 8192)).monotone count)

theorem turnGap : budget turn + 4 ≤ TrimSeed.turn := by
  have paid : TrimSeed.charge (budget turn + 4) ≤ threshold :=
    (Trim.priceMono (strength turn turnPos)).trans edge.1
  exact le_of_not_gt fun lt => (not_le_of_gt TrimSeed.edge.2)
    ((TrimSeed.chargeMono lt).trans paid)

theorem affordable {k i : ℕ} (tr : InitialSegments k i) (count : k ≤ 2) :
    i ≤ turn ∧ budget i ≤ limit ∧ G i ≤ width := by
  have paid := (initial tr).trans (Sharper.ticksMono.monotone (by omega : 1+k ≤ 3))
  have lo : i ≤ turn := le_of_not_gt fun h => (not_le_of_gt edge.2) ((chargeMono h).trans paid)
  exact ⟨lo,Compact.budgetMono lo,finite_level_input 6 (max_le_max le_rfl (Nat.add_le_add_right lo 32))⟩

theorem large : max 8192 (turn+32) < width := G_covers _
theorem cheap : width ≤ limit := Sharper.money _
theorem tiny : accessCost (width+4) ≤ limit := Sharper.overhead _
theorem space : width+4 ≤ TrimSeed.width := by
  have a := cheap
  have b : limit + 4 ≤ TrimSeed.turn := turnGap
  have c := TrimSeed.large
  omega

theorem strictLimit : limit < TrimSeed.limit := by
  have b : limit + 4 ≤ TrimSeed.turn := turnGap
  have c := TrimSeed.large.trans_le TrimSeed.cheap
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

theorem steps : Order.succ (Order.succ cut) ≤ TrimSeed.cut := by
  have name := max_spells index (show 0<width by have := large; omega)
  exact below (lim.succ_lt (lim.succ_lt smaller)) name.successor.successor space

theorem strictCut : cut < TrimSeed.cut :=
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

theorem reduction : Refined.lift ceiling ≤ TrimSeed.ceiling := by
  have h := Finset.min'_mem TrimSeed.values ⟨_, TrimSeed.start⟩
  obtain ⟨x,hx,e⟩ := Finset.mem_image.mp h
  have px := strictLimit.le.trans (Finset.mem_Icc.mp hx).1
  have u := (universal px).trans (Nat.sub_le _ _)
  exact Nat.le_sub_one_of_lt (((Refined.monotone u).trans_lt
    (gap px steps TrimSeed.smaller.le)).trans_eq e)

theorem strict : ceiling < TrimSeed.ceiling := by
  apply lt_of_lt_of_le _ reduction
  apply Refined.grow
  obtain ⟨x,hx,e⟩ := Finset.mem_image.mp (Finset.min'_mem values ⟨_,start⟩)
  have big := large.trans_le (cheap.trans (Finset.mem_Icc.mp hx).1)
  have high := Standard.F_grows cut (by omega : 0 < x)
  unfold ceiling
  omega

#print axioms seed
#print axioms turnPos
#print axioms turnGap
#print axioms strictLimit
#print axioms strictCut
#print axioms tight
#print axioms universal
#print axioms reduction
#print axioms strict
end TreeBounds.RapidSeed
end
