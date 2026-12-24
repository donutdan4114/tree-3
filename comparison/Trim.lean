import Refined

/-! A diagonal clock for the length of the initial low runs.
Charge a much faster-growing function of the turn number while retaining
the same spelling-length bound and the same number of calls at S₃. -/
noncomputable section
namespace TreeBounds.Trim
open StandardTransfer Ordinal Function
open TreeThree.ClockMath (bisect adjacent)
open TreeThree.Bracket (score)
open Sharper (ticks threshold ticksStep money)
open scoped Ordinal

def diag (y : ℕ) := F (y:O) y
def J (i : ℕ) := diag^[i+1] 8192
def price (i : ℕ) := budget (J i)

theorem grow (x : ℕ) (h : 0 < x) : x < diag x := fast_grows paperSystem _ _ h

theorem base (i : ℕ) : 8192+i ≤ diag^[i] 8192 :=
  iterate_grows grow (by decide : 0 < 8192) i

theorem jMono : StrictMono J := fun _ _ h =>
  iterate_mono_count grow (by decide : 0 < 8192) (Nat.add_lt_add_right h 1)

theorem priceMono : Monotone price := Compact.budgetMono.comp jMono.monotone

theorem strong (i : ℕ) : budget i + 4 ≤ J i := by
  rw [J, iterate_succ_apply']
  let y := diag^[i] 8192
  have byy : 8192+i ≤ y := base i
  have py : 0 < y := by omega
  have a : budget i ≤ F 7 y := finite_level_input 7 (by omega : max 8192 (i+32) ≤ y)
  have b : F 7 y + 4 ≤ F 8 y := by
    rw [show (8:O)=Order.succ 7 by norm_num [Order.succ_eq_add_one]]
    unfold F
    rw [fast_succ]
    have h := iterate_grows (fast_grows paperSystem 7)
      (py.trans (fast_grows paperSystem 7 _ py)) 4
    rw [← iterate_succ_apply] at h
    exact h.trans ((iterate_mono_count (fast_grows paperSystem 7) py).monotone
      (by omega : 4+1 ≤ y))
  exact (Nat.add_le_add_right a 4).trans (b.trans (finite_level_index py (by omega : 8 ≤ y)))

theorem three {y : ℕ} (hy : 8192 ≤ y) : budget (diag y) ≤ F ((y+1:ℕ):O) y := by
  let f := F (y:O)
  have p : 0 < y := by omega
  have d := grow _ p
  have a : F 1 (diag y) ≤ f (diag y) :=
    by simpa [f] using finite_level_index (p.trans d) (by omega : 1 ≤ y)
  rw [one_applied] at a
  have cost : budget (diag y) ≤ F 7 (f (diag y)) :=
    finite_level_input 7 (by omega : max 8192 (diag y+32) ≤ f (diag y))
  have higher : F 7 (f (diag y)) ≤ f (f (diag y)) :=
    finite_level_index (by omega : 0 < f (diag y)) (by omega : 7 ≤ y)
  refine (cost.trans higher).trans ?_
  rw [Nat.cast_succ, ← Order.succ_eq_add_one]
  unfold F
  rw [fast_succ]
  exact (iterate_mono_count (fast_grows paperSystem (y:O)) p).monotone (by omega : 3 ≤ y)

theorem step {u x : ℕ} {a : O} (lo : S 0 < a) (hi : a ≤ S 4)
    (hu : 8192 ≤ u) (h : u+1 ≤ x) : budget (diag u) ≤ Standard.F a x := by
  have p : 0 < x := by omega
  exact (three hu).trans ((finite_level_input (u+1) (by omega : u ≤ x)).trans
    ((finite_level_index p h).trans (finite_bound Sharper.estimates p
      ((nat_lt_omega0 x).trans ((omega_lt_S 0).trans lo)).le hi)))

theorem next {i x : ℕ} {a : O} (cash : price i ≤ x) (lo : S 0 < a)
    (hi : a ≤ S 4) : price (i+1) ≤ Standard.F a x := by
  have h : max 8192 (J i+32) < x :=
    (G_covers (J i)).trans_le ((money _).trans cash)
  have big : 8192+(i+1) ≤ J i := base (i+1)
  rw [price, J, iterate_succ_apply']
  exact step (u:=J i) lo hi (by omega) (by omega)

theorem original {i x : ℕ} (cash : price i ≤ x) : budget i ≤ x := by
  have h : 8192+(i+1) ≤ J i := base (i+1)
  exact (Compact.budgetMono (by omega : i ≤ J i)).trans cash

private theorem first : 8193 ≤ ticks 1 := by
  have f : F 3 3 ≤ ticks 1 := finite_bound Sharper.estimates (by decide : 0 < 3)
    ((nat_lt_omega0 _).trans (omega_lt_S 3)).le (S_strict.monotone (by decide))
  apply le_trans _ f
  rw [ResidualBudget.third]
  have a : F 2 (F 2 3) ≤ (F 2)^[3] 3 :=
    (iterate_mono_count (fast_grows paperSystem 2) (by decide : 0<3)).monotone
      (by decide : 2 ≤ 3)
  exact le_trans (by rw [two_applied 3, two_applied]; decide) a

/-- Low-block induction with a stronger postcondition. Its final call
pays the next move as well. The lower bound on a is needed at length zero. -/
theorem prepaid {i x d : ℕ} {a : O} (seg : LowRun i a d) (cash : price i ≤ x)
    (lo : S 0 < a) (hi : a ≤ S 4) :
    price (i+d+1) ≤ Standard.F a x := by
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
    price i ≤ ticks (2+k) := by
  induction tr with
  | start =>
    rw [ticksStep]
    exact step (u:=8192) (S_strict (by decide)) (S_strict.monotone (by decide)) le_rfl first
  | more _ seg ih =>
    rw [← Nat.add_assoc, ticksStep]
    exact prepaid seg ih (S_strict (by decide)) (S_strict.monotone (by decide))

def turn := bisect price threshold 0 (threshold+1)
def width := G turn
def limit := budget turn
def cut := M index width

theorem seed : price 0 ≤ threshold :=
  (initial InitialSegments.start).trans (Sharper.ticksMono.monotone (by decide : 2+0 ≤ 4))

theorem edge : price turn ≤ threshold ∧ threshold < price (turn+1) := by
  have big := (G_covers (J (threshold+1))).trans_le (money _)
  have h : 8192+(threshold+1+1) ≤ J (threshold+1) := base _
  exact adjacent priceMono seed (by unfold price; omega : threshold < price (threshold+1))

theorem turnGap : J turn ≤ Compact.turn := by
  by_contra! h
  exact (not_le_of_gt Compact.edge.2) ((Compact.budgetMono h).trans edge.1)

theorem affordable {k i : ℕ} (tr : InitialSegments k i) (count : k ≤ 2) :
    i ≤ turn ∧ budget i ≤ limit ∧ G i ≤ width := by
  have paid := (initial tr).trans (Sharper.ticksMono.monotone (by omega : 2+k ≤ 4))
  have lo : i ≤ turn := le_of_not_gt fun h => (not_le_of_gt edge.2) ((priceMono h).trans paid)
  exact ⟨lo,Compact.budgetMono lo,finite_level_input 6 (max_le_max le_rfl (Nat.add_le_add_right lo 32))⟩

theorem large : max 8192 (turn+32) < width := G_covers _
theorem cheap : width ≤ limit := Sharper.money _
theorem tiny : accessCost (width+4) ≤ limit := Sharper.overhead _
theorem space : width+4 ≤ Compact.width := by
  have a := cheap
  have b : limit + 4 ≤ Compact.turn := (strong _).trans turnGap
  have c := Compact.large
  omega

theorem strictLimit : limit < Compact.limit := by
  have b : limit + 4 ≤ Compact.turn := (strong _).trans turnGap
  have c := Compact.large.trans_le Compact.cheap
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

theorem steps : Order.succ (Order.succ cut) ≤ Compact.cut := by
  have name := max_spells index (show 0<width by have := large; omega)
  exact below (lim.succ_lt (lim.succ_lt smaller)) name.successor.successor space

theorem strictCut : cut < Compact.cut :=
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

theorem reduction : score^[ceiling] ceiling ≤ Compact.ceiling := by
  have h := Finset.min'_mem Compact.values ⟨_, Compact.start⟩
  obtain ⟨x,hx,e⟩ := Finset.mem_image.mp h
  have px := strictLimit.le.trans (Finset.mem_Icc.mp hx).1
  have u := (universal px).trans (Nat.sub_le _ _)
  exact Nat.le_sub_one_of_lt (((Refined.monotone u).trans_lt
    (gap px steps Compact.smaller.le)).trans_eq e)

#print axioms turnGap
#print axioms strictLimit
#print axioms strictCut
#print axioms tight
#print axioms universal
#print axioms reduction
end TreeBounds.Trim
end
