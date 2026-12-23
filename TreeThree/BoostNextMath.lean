import TreeThree.BoostNextBox

/-! Replay on level h+1 uses arbitrarily many level h replays in
each block. The next allowance is quadratic in h. -/
namespace TreeThree.BoostNext
open SafeGrowth GoucherRuns
open MarkerGrowth (iterate)

def cost (h : Nat) := 3*h*h + 10*h + 3

theorem advance (h : Nat) : cost (h+1) = cost h + 8 + price h := by
  unfold cost price width
  simp only [Nat.mul_succ,Nat.add_mul]
  omega

theorem minCost (h : Nat) : 3 ≤ cost h := by unfold cost; omega

theorem bounded (h : Nat) : cost (h+1) ≤ cost h * 8 := by
  rw [advance]
  unfold cost price width
  omega

noncomputable def power (n : Nat) : Nat → Nat → Nat
  | 0 => gain
  | h+1 => fun m => iterate (fun x => iterate (power n h) x n) m 0

noncomputable def pay (n h x : Nat) := iterate (power n h) x n

theorem step (n h m : Nat) : power n (h+1) m = iterate (pay n h) m 0 := by
  rw [power]
  rfl

theorem one (n : Nat) : power n 1 = jump n := by
  funext x
  rw [power,power]
  rfl

def Strong (g : Nat → Nat) (e : Nat) := ∀ x, 20 ≤ x → e*x+1 ≤ g x

variable {g : Nat → Nat} {h n x m a b : Nat}

theorem gainSteps (s : Strong g (cost h)) (lo : 20 ≤ x) (d : Nat) :
    x+20*d ≤ iterate g d x := by
  induction d with
  | zero => simp [iterate]
  | succ d ih =>
    rw [last,Nat.mul_succ]
    have a := Nat.mul_le_mul_right (iterate g d x) (minCost h)
    have b := s (iterate g d x) (by omega)
    omega

theorem forward (s : Strong g (cost h)) (lo : 20 ≤ x) (ab : a ≤ b) :
    iterate g a x ≤ iterate g b x := by
  have hi := gainSteps s lo a
  have k := gainSteps s (show 20 ≤ iterate g a x by omega) (b-a)
  rw [← plus,Nat.add_sub_of_le ab] at k
  omega

theorem high (s : Strong (power n h) (cost h)) (lo : 20 ≤ n) (x : Nat) :
    x+20 ≤ pay n h x := by
  have := gainSteps s lo x
  unfold pay
  omega

theorem payUp (s : Strong (power n h) (cost h)) (lo : 20 ≤ n) (x : Nat) :
    x < pay n h x := by have := high s lo x; omega

theorem monotonePower (s : Strong (power n h) (cost h)) (lo : 20 ≤ n) :
    Monotone (power n (h+1)) := by
  intro a b le
  rw [step, step]
  exact iterSteps (payUp s lo) le

theorem many (s : Strong (power n h) (cost h)) (mon : Monotone (power n h)) (lo : 20≤n)
    (start : 2 ≤ m) : iterate (power n h) 18 m ≤ power n (h+1) m := by
  let y := iterate (pay n h) (m-2) 0
  have head : m-2 ≤ y := by simpa [y] using iterGrow _ (payUp s lo) (m-2) 0
  have size := high s lo y
  have big : m ≤ iterate (power n h) m n := by have := gainSteps s lo m; omega
  have u := iterMono (g:=power n h) (fun e => mon e) 18 big
  rw [←plus] at u
  have v := forward s lo (show m+18 ≤ pay n h y by omega)
  have eq : power n (h+1) m = pay n h (pay n h y) := by
    rw [step,show m=m-2+1+1 by omega,last,last]
  rw [eq]
  exact u.trans v

theorem triple (s : Strong g (cost h)) (lo : 20 ≤ x) : cost (h+1)*x + 1 ≤ iterate g 3 x := by
  have a := s x lo
  have a' := Nat.mul_le_mul_right x (minCost h)
  have b := s (g x) (by omega)
  have b' := Nat.mul_le_mul_right (g x) (minCost h)
  have c := s (g (g x)) (by omega)
  have cap := Nat.mul_le_mul_right x (bounded h)
  rw [Nat.mul_assoc] at cap
  have l := Nat.mul_le_mul_left (cost h) (show 8*x ≤ g (g x) by omega)
  change _ ≤ g (g (g x))
  omega

theorem sound (lo : 20≤n) (h : Nat) :
    Strong (power n h) (cost h) ∧ Monotone (power n h) := by
  induction h with
  | zero =>
    rw [power]
    exact ⟨fun _ hx => funds hx,fun _ _ h => gainMono h⟩
  | succ h ih =>
    refine ⟨?_,monotonePower ih.1 lo⟩
    intro x hx
    exact (triple ih.1 hx).trans ((forward ih.1 hx (by decide : 3 ≤ 18)).trans
      (many ih.1 ih.2 lo (by omega)))

theorem up (lo : 20≤n) (h : Nat) (x : Nat) : x < pay n h x :=
  payUp (sound lo h).1 lo x

theorem scale (lo : 20≤n) (start : 20≤m) (h d : Nat) :
    iterate (power n h) (18*d) m ≤ iterate (power n (h+1)) d m := by
  obtain ⟨s,mon⟩ := sound lo h
  induction d with
  | zero => rw [Nat.mul_zero,iterate,iterate]
  | succ d ih =>
    have := gainSteps (sound lo (h+1)).1 start d
    rw [Nat.mul_succ,plus,last (power n (h+1))]
    exact (iterMono (g:=power n h) (fun e => mon e) 18 ih).trans
      (many s mon lo (by omega))

#print axioms sound
#print axioms scale
end TreeThree.BoostNext
