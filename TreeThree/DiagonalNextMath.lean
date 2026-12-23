import TreeThree.DiagonalNextLayer

/-! A chain of replays is diagonalized by using the next allowance
as a level index. The result can itself be fed to the same argument. -/
namespace TreeThree.DiagonalNext
open SafeGrowth (gain gainMono gainWeak funds plus last iterSteps iterMono)
open GoucherRuns (weak iterGrow)
open BoostNext (Strong cost gainSteps forward)
open MarkerGrowth (iterate)

def Fast (g : Nat → Nat) := Strong g (cost 0) ∧ Monotone g
def Chain (F : Nat → Nat → Nat) :=
  (∀ i, Fast (F i)) ∧ ∀ i x, 20 ≤ x → iterate (F i) 18 x ≤ F (i+1) x

def bill (n : Nat) (g : Nat → Nat) (x : Nat) := iterate g x n
def more (n : Nat) (g : Nat → Nat) (m : Nat) := iterate (bill n g) m 0
def diag (n : Nat) (F : Nat → Nat → Nat) (x : Nat) := F x n
def jump (n : Nat) (F : Nat → Nat → Nat) (m : Nat) := iterate (diag n F) m 0

variable {g : Nat → Nat} {F : Nat → Nat → Nat} {n x m i h : Nat}

theorem high (s : Fast g) (lo : 20 ≤ n) (x : Nat) : x+20 ≤ bill n g x := by
  have := gainSteps s.1 lo x
  unfold bill
  omega

theorem up (s : Fast g) (lo : 20 ≤ n) (x : Nat) : x < bill n g x :=
  lt_of_lt_of_le (by omega) (high s lo x)

theorem many (s : Fast g) (lo : 20 ≤ n) (start : 2 ≤ m) :
    iterate g 18 m ≤ more n g m := by
  let y := iterate (bill n g) (m-2) 0
  have head : m-2 ≤ y := by simpa [y] using iterGrow _ (up s lo) (m-2) 0
  have size := high s lo y
  have big : m ≤ iterate g m n := by have := gainSteps s.1 lo m; omega
  have u := iterMono (g:=g) (fun e => s.2 e) 18 big
  rw [←plus] at u
  have v := forward s.1 lo (show m+18 ≤ bill n g y by omega)
  have eq : more n g m = bill n g (bill n g y) := by
    rw [more,show m=m-2+1+1 by omega,last,last]
  rw [eq]
  exact u.trans v

theorem rapid (s : Fast g) (lo : 20 ≤ n) : Fast (more n g) := by
  refine ⟨fun x hx => ?_,fun _ _ le => iterSteps (up s lo) le⟩
  exact (s.1 x hx).trans ((forward s.1 hx (by decide : 1 ≤ 18)).trans (many s lo (by omega)))

theorem taller (c : Chain F) (k : 20 ≤ x) (le : i ≤ h) : F i x ≤ F h x := by
  induction h,le using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ h _ ih =>
    exact ih.trans ((forward (c.1 h).1 k (by decide : 1 ≤ 18)).trans (c.2 h x k))

theorem dominant (c : Chain F) (lo : 20 ≤ n) (x : Nat) : bill n (F 1) x ≤ diag n F x := by
  cases x with
  | zero =>
    have := gainSteps (c.1 0).1 lo 1
    exact (Nat.le_add_right _ _).trans this
  | succ x =>
    induction x with
    | zero => rfl
    | succ x ih =>
      have s := (c.1 (x+1)).1
      have big := gainSteps s lo 1
      change n + 20*1 ≤ diag n F (x+1) at big
      have a := (c.1 1).2 ih
      have b := taller c (show 20 ≤ diag n F (x+1) by omega) (show 1≤x+1 by omega)
      have d := (forward s lo (by decide : 2 ≤ 18)).trans (c.2 _ n lo)
      unfold bill
      rw [last]
      exact a.trans (b.trans d)

theorem big (c : Chain F) (lo : 20 ≤ n) (x : Nat) : x+20 ≤ diag n F x :=
  (high (c.1 1) lo _).trans (dominant c lo x)

theorem diagUp (c : Chain F) (lo : 20 ≤ n) (x : Nat) : x < diag n F x :=
  (up (c.1 1) lo x).trans_le (dominant c lo x)

theorem bigger (c : Chain F) (lo : 20 ≤ n) (x : Nat) : more n (F 1) x ≤ jump n F x := by
  rw [more,jump]
  induction x with
  | zero => exact Nat.le_refl _
  | succ x ih =>
    rw [last,last (diag n F)]
    exact (forward (c.1 1).1 lo ih).trans (dominant c lo _)

theorem raises (c : Chain F) (lo : 20 ≤ n) (hx : 20 ≤ x) :
    iterate (F 1) 18 x ≤ jump n F x := (many (c.1 1) lo (by omega)).trans (bigger c lo _)

theorem leap (c : Chain F) (lo : 20 ≤ n) (hx : 20 ≤ x) :
    iterate (F 0) 18 x ≤ jump n F x :=
  (c.2 _ x hx).trans ((forward (c.1 1).1 hx (by decide : 1 ≤ 18)).trans (raises c lo hx))

theorem rapidJump (c : Chain F) (lo : 20 ≤ n) : Fast (jump n F) :=
  ⟨fun x hx => ((rapid (c.1 1) lo).1 x hx).trans (bigger c lo _),
    fun _ _ le => iterSteps (diagUp c lo) le⟩

theorem highLevel (c : Chain F) (lo : 20 ≤ n) (le : i < m) : diag n F i ≤ jump n F m := by
  have enough : i ≤ iterate (diag n F) i 0 := by
    have := iterGrow (diag n F) (diagUp c lo) i 0
    omega
  have t := taller c lo enough
  have h := iterSteps (x:=0) (diagUp c lo) (show i+1 ≤ m from le)
  rw [last] at h
  exact t.trans h

noncomputable def rowFn (n : Nat) (g : Nat → Nat) : Nat → Nat → Nat
  | 0 => g
  | h+1 => more n (rowFn n g h)

theorem rowChain (lo : 20 ≤ n) (s : Fast g) : Chain (rowFn n g) := by
  have p (i : Nat) : Fast (rowFn n g i) := by
    induction i with
    | zero => exact s
    | succ i ih => exact rapid ih lo
  exact ⟨p,fun i _ hx => many (p i) lo (by omega)⟩

noncomputable def family (n : Nat) : Nat → Nat → Nat
  | 0 => gain
  | r+1 => jump n (rowFn n (family n r))

theorem chain (lo : 20 ≤ n) : Chain (family n) := by
  have p (i : Nat) : Fast (family n i) := by
    induction i with
    | zero => exact ⟨fun _ hx => funds hx,fun _ _ h => gainMono h⟩
    | succ i ih => exact rapidJump (rowChain lo ih) lo
  exact ⟨p,fun i _ hx => leap (rowChain lo (p i)) lo hx⟩

noncomputable def super (n : Nat) := jump n (family n)

theorem old (n : Nat) : family n 1 = BoostNext.jump n := by
  have e : rowFn n gain = BoostNext.power n := by
    funext i
    induction i with
    | zero => rfl
    | succ i ih => rw [rowFn,ih,BoostNext.power]; rfl
  rw [family,family,e]
  rfl

end TreeThree.DiagonalNext
