import TreeThree.BandPlay

/-!
At rank zero the number of short arms counts down through the iterations
of a function. At positive rank one preliminary block buys enough turns
to use the input as the number of copies of the next lower rank.
-/
namespace TreeThree.Band
open FundingShapes GoucherRuns
open MarkerGrowth (iterate)

/-- The same family supports both a cheap preliminary game and a long
game computing g. The parameters h and c are the input floor and overhead. -/
structure Engine (A : Bi → Prop) (h c : Nat) (g : Nat → Nat) : Prop where
  good : Good A
  rise : ∀ x, h ≤ x → x ≤ g x
  warm : ∀ x t, x+c ≤ t → Play A t (2*weak x)
  main : ∀ x t, h ≤ x → 2*x+c ≤ t → Play A t (2*g x)

variable {A : Bi → Prop} {g : Nat → Nat} {h c d r : Nat}

/-- Quadratic room for the variable number and size of inner bands. -/
theorem reserve {x : Nat} (hx : 9 ≤ x) : x*x ≤ weak x := by
  apply Nat.le_trans _ (Spine.weakExp x (by omega))
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ x lo ih =>
    have sq : 3*x ≤ x*x := Nat.mul_le_mul_right _ (by omega : 3 ≤ x)
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

private theorem warmNext (ok : Good A) (e : Engine (Top A d r) h c g)
    (x t : Nat) (fit : x+(c+(2*d+2)) ≤ t) :
    Play (Top A d (r+1)) t (2*weak x) := by
  have a := e.warm x (t-(2*d+1)) (by omega)
  have b : Play (Stack A d r) (t-(2*d+1)) (2*weak x) :=
    a.weaken includeTop (Nat.le_refl _)
  exact (single ok b (by omega)).top (Nat.le_refl _)

private theorem advance (e : Engine A h c g) (n x : Nat) (hx : h ≤ x) :
    x ≤ iterate g n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih => exact (e.rise x hx).trans (ih (g x) (hx.trans (e.rise x hx)))

/-- Use the short-arm values m,m-1,...,0, once each. -/
private theorem counters (ok : Good A) (e : Engine (Top A 0 r) h c g)
    (m x t : Nat) (hx : h ≤ x) (fit : 2*x+c+m+1 ≤ t) :
    ∃ n, Play (Heads A 0 r m) t n ∧ 2*iterate g (m+1) x ≤ n := by
  induction m generalizing x t with
  | zero =>
    have a := e.main x (t-1) hx (by omega)
    exact ⟨_,single ok (a.weaken includeTop (Nat.le_refl _)) (by omega),Nat.le_refl _⟩
  | succ m ih =>
    have a := e.main x (t-(2*0+m+2)) hx (by omega)
    obtain ⟨n,b,le⟩ := ih (g x) (t+2*g x) (hx.trans (e.rise _ hx)) (by omega)
    have joined := push ok (by omega) (a.weaken includeTop (Nat.le_refl _)) b
    exact ⟨_,joined,le.trans (Nat.le_add_left _ _)⟩

private theorem zeroNext (ok : Good A) (e : Engine (Top A 0 r) h c g) (floor : 9 ≤ h) :
    Engine (Top A 0 (r+1)) h (c+(2*0+2)) (op 0 g) := by
  refine ⟨topGood ok _ _,fun x hx => advance e x x hx,warmNext ok e,?_⟩
  intro x t hx fit
  obtain ⟨m,rfl⟩ : ∃ m, x=m+1 := ⟨x-1, by omega⟩
  have warm := e.warm (m+1) (t-(2*0+m+2)) (by omega)
  have room := weakGrow (m+1)
  obtain ⟨n,b,le⟩ := counters ok e m (m+1) (t+2*weak (m+1)) hx (by omega)
  have joined := push ok (by omega) (warm.weaken includeTop (Nat.le_refl _)) b
  exact joined.top (le.trans (Nat.le_add_left _ _))

/-- A new largest band has two settings of the short counter.
The first block funds x copies of rank d under the second setting. -/
private theorem higherNext (ok : Good A) (e : Engine (Top A (d+1) r) h c g)
    (floor : 9 ≤ h) (depth : d+1 ≤ h)
    (inner : ∀ k, Engine (Top (Top A (d+1) r) d k) h (c+(2*d+2)*k) (times (op d) g k)) :
    Engine (Top A (d+1) (r+1)) h (c+(2*(d+1)+2)) (op (d+1) g) := by
  refine ⟨topGood ok _ _,fun x hx => (inner x).rise x hx,warmNext ok e,?_⟩
  intro x t hx fit
  have warm := e.warm x (t-(2*(d+1)+2)) (by omega)
  have bound : (2*d+2)*x ≤ 2*weak x := by
    rw [show 2*d+2=2*(d+1) by omega, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_right x (depth.trans hx)).trans
      (reserve (floor.trans hx)))
  have main := (inner x).main x (t+2*weak x-(2*(d+1)+1)) hx (by omega)
  have tail : Play (Stack A (d+1) r) (t+2*weak x-(2*(d+1)+1)) (2*times (op d) g x x) :=
    main.weaken (fun a => expand (includeTop a)) (Nat.le_refl _)
  have b := single ok tail (by omega)
  have joined := push (d:=d+1) (m:=0) ok (by omega) (warm.weaken includeTop (Nat.le_refl _)) b
  exact joined.top (Nat.le_add_left _ _)

/-- Any finite rank is allowed. Its overhead is linear in the number of
repetitions, even though the input can grow between individual blocks. -/
theorem engine (floor : 9 ≤ h) (depth : d ≤ h) (e : Engine A h c g) (r : Nat) :
    Engine (Top A d r) h (c+(2*d+2)*r) (times (op d) g r) := by
  induction d generalizing A c g r with
  | zero =>
    induction r with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero,Top,times] using e
    | succ r ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,times]
      exact zeroNext e.good ih floor
  | succ d ih =>
    induction r with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero,Top,times] using e
    | succ r step =>
      rw [Nat.mul_succ,← Nat.add_assoc,times]
      exact higherNext e.good step floor depth (ih (by omega) step)

theorem start (h : Nat) : Engine Bottom h 4 weak :=
  ⟨bottomGood,fun x _ => (weakGrow x).le,bottomPlay,fun x t _ fit => bottomPlay x t (by omega)⟩

#print axioms reserve
#print axioms engine
end TreeThree.Band
