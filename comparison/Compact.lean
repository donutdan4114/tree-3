import ScoreCost

/-! Invert the cost bound before choosing a spelling length.
Only G i symbols are used, even though the access proof pays budget i.
The separation between the estimates survives projection through the
entire arithmetic endgame. -/
noncomputable section
namespace TreeBounds.Compact
open StandardTransfer Ordinal Function
open TreeThree.ClockMath (bisect adjacent)
open TreeThree.Bracket (score)
open Sharper (threshold)
open scoped Ordinal

def turn := bisect budget threshold 0 (threshold+1)
def width := G turn
def limit := budget turn
def cut := M index width

theorem budgetMono : Monotone budget := fun _ _ h =>
  finite_level_input 7 (max_le_max le_rfl (Nat.add_le_add_right h _))

theorem seed : budget 0 ≤ threshold :=
  (Sharper.initial InitialSegments.start).trans (Sharper.ticksMono.monotone (by decide : 2+0 ≤ 4))

theorem edge : limit ≤ threshold ∧ threshold < budget (turn+1) := by
  have big := (G_covers (threshold+1)).trans_le (Sharper.money _)
  exact adjacent budgetMono seed (by omega : threshold < budget (threshold+1))

theorem affordable {k i : ℕ} (tr : InitialSegments k i) (count : k ≤ 2) :
    i ≤ turn ∧ budget i ≤ limit ∧ G i ≤ width := by
  have paid := (Sharper.initial tr).trans (Sharper.ticksMono.monotone (by omega : 2+k ≤ 4))
  have lo : i ≤ turn := le_of_not_gt fun h => (not_le_of_gt edge.2) ((budgetMono h).trans paid)
  exact ⟨lo,budgetMono lo,finite_level_input 6 (max_le_max le_rfl (Nat.add_le_add_right lo 32))⟩

theorem large : max 8192 (turn+32) < width := G_covers _
theorem cheap : width ≤ limit := Sharper.money _
theorem tiny : accessCost (width+4) ≤ limit := Sharper.overhead _
theorem space : width+4 ≤ threshold := by
  have a : 4*(width+4)+4 < 2^(4*(width+4)+4) := Nat.lt_two_pow_self
  have b : 2^(4*(width+4)+4) < 2^(2^(4*(width+4)+4)) := Nat.lt_two_pow_self
  have h := tiny.trans edge.1
  unfold accessCost at h
  omega

private theorem lim : IsLimit index := isLimit_add _ (S_limit 0)
theorem smaller : cut < index := M_lt lim.pos _

private theorem below {b : O} {n : ℕ} (small : b < index)
    (name : SpellsForest n [b]) (len : n ≤ width) : b ≤ cut :=
  Finset.le_sup (f:=id) (s:=((values width).filter (· < index)))
    (Finset.mem_filter.mpr ⟨(mem_values _ _).2 (name.weaken len), small⟩)

theorem lower : S 3 ≤ cut := by
  have h : S 3 < index := by
    simpa [index] using (isNormal_add_right (S 3)).strictMono (S_pos 0)
  exact below h (atom_spells (by simp [atoms])) (by have := large; omega)

theorem steps : Order.succ (Order.succ cut) ≤ Sharper.cut := by
  have name := max_spells index (show 0<width by have := large; omega)
  exact Sharper.below (lim.succ_lt (lim.succ_lt smaller)) name.successor.successor space

theorem strictCut : cut < Sharper.cut :=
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

theorem single {x : ℕ} (hx : limit ≤ x) : score (Standard.F cut x) < Standard.F Sharper.cut x := by
  have ge := large.trans_le (cheap.trans hx)
  have big := Standard.F_grows cut (by omega : 0 < x)
  have m (k : ℕ) (pos : 0 < k) : score k ≤ score^[k] k := by
    cases k with
    | zero => exact False.elim (by omega)
    | succ k =>
      rw [iterate_succ_apply']
      exact TreeThree.Bracket.mono (by
        have gen (i j : ℕ) : j ≤ score^[i] j := by
          induction i with
          | zero => exact le_rfl
          | succ i ih => rw [iterate_succ_apply']; exact ih.trans (TreeThree.Bracket.grows _)
        exact gen _ _)
  exact (m _ (by omega)).trans_lt (gap hx steps Sharper.smaller.le)

def upper := min (Standard.F cut limit - 1)
  (min (Standard.F cut threshold - 1) (Standard.F cut Sharper.time - 1))

theorem comparison :
    FriedmanOrderBridge.TREE 3 ≤ upper ∧
    score upper ≤ min (Sharper.high-1) (Standard.F Sharper.cut threshold-1) := by
  have up {x : ℕ} (hx : limit ≤ x) :=
    Nat.le_sub_one_of_lt (family le_rfl smaller.le hx)
  have ht := edge.1.trans Sharper.enough
  refine ⟨le_min (up le_rfl) (le_min (up edge.1) (up ht)),le_min ?_ ?_⟩
  · have le : upper ≤ Standard.F cut Sharper.time - 1 :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact Nat.le_sub_one_of_lt ((TreeThree.Bracket.mono (le.trans (Nat.sub_le _ _))).trans_lt (single ht))
  · have le : upper ≤ Standard.F cut threshold - 1 :=
      (min_le_right _ _).trans (min_le_left _ _)
    exact Nat.le_sub_one_of_lt ((TreeThree.Bracket.mono (le.trans (Nat.sub_le _ _))).trans_lt (single edge.1))

/-- Section 21, page 63, also uses this smaller input. -/
def alternative := Standard.F (S 3+2) 3

theorem available : limit ≤ alternative := by
  let f := Standard.F (S 3)
  let g := Standard.F (Order.succ (S 3))
  have h : 3 ≤ g 3 := (Standard.F_grows _ (by decide : 0<3)).le
  have next : g (g 3) ≤ alternative := by
    have e : S 3 + 2 = Order.succ (Order.succ (S 3)) := by
      rw [Order.succ_eq_add_one,Order.succ_eq_add_one,add_assoc,show (1:O)+1=2 by norm_num]
    unfold alternative
    rw [e]
    exact low_block_payment Standard.system (by decide : 2 ≤ 3)
      (Relation.ReflTransGen.refl (a:=Order.succ (Order.succ (S 3))))
  have first : threshold = f (g 3) := by
    have e : g 3 = f^[3] 3 := fast_succ _ _ _
    rw [e]
    exact iterate_succ_apply' f 3 3
  have pay : f (g 3) ≤ g (g 3) :=
    successor_dominates _ _ ((by decide : 0 < 3).trans_le h)
  exact edge.1.trans (first.le.trans (pay.trans next))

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

#print axioms available
#print axioms tight
#print axioms universal

#check family
#check comparison
#print axioms family
#print axioms strictCut
#print axioms gap
#print axioms comparison
end TreeBounds.Compact
end
