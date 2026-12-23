import TreeThree.DiagonalNextCost

/-! Finite levels use one extra replay to cover the linear cost
of moving to the next block. Diagonal levels use a second replay
to cover the cost of moving up through the varying side levels. -/
namespace TreeThree.DiagonalNext
open GlobalExchange
open DGoal (Safe)
open SafeGrowth (Low last)
open BoostNext (Scheme width gainSteps)
open MarkerGrowth (iterate)

def Can (P : Small.Bi → Prop) (e : Nat) (g : Nat → Nat) :=
  ∀ {m t}, 0 < m → m ≤ peak t P → g m ≤ peak (t+e) P

variable {r n h k e m t : Nat} {g : Nat → Nat} {F : Nat → Nat → Nat}
  {P S : Small.Bi → Prop}

theorem widen (sub : ∀ {A}, P A → S A) (has : m ≤ peak t P) : m ≤ peak t S := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec t P).1
  exact has.trans (len.ge.trans ((peakSpec t S).2 xs ok (fun T m => sub (all T m))))

theorem times (s : Fast g) (can : Can P e g) (start : 20 ≤ m)
    (has : m ≤ peak t P) (d : Nat) :
    iterate g d m ≤ peak (t+e*d) P := by
  induction d with
  | zero => simpa [iterate] using has
  | succ d ih =>
    have big := gainSteps s.1 start d
    rw [last,Nat.mul_succ,← Nat.add_assoc]
    exact can (by omega) ih

theorem finite (lo : 20 ≤ n) (base : n ≤ peak 8 Low)
    (init : Can (Layer (2*r)) (price r 0) (family n r)) (h : Nat) :
    Can (Game r h) (price r h) (level n r h) := by
  induction h with
  | zero => exact init
  | succ h ih =>
    have f := (rowSound lo r).1 h
    have start : n ≤ peak 8 (Game r h) := widen (fun a => beginGame a r h) base
    let g := level n r h
    let b := price r h
    let tax := width h*(mark (2*r)).nodes.length + 2
    have scheme : Scheme (Game r (h+1)) (Game r h) (box (mark (2*r)) (width h))
        tax (fun x => 8+b*(x+1)) (bill n g) := by
      refine ⟨fun hx ha => fee (row hx).1.1.1 (row ha).1.1.1,keepGame,?_,?_⟩
      · intro X Y A B hx hy ha hb
        exact order (row hx).1.1.1 (row hy).1.1.1 (row ha).1.1.1 (row hb).1.1.1
          (inside (row hb).1.1.1 (row hb).2)
      intro x
      have large : x+20 ≤ bill n g x := high f lo x
      have cap := times f ih lo start (x+1)
      rw [last] at cap
      have paid : b*bill n g x + 1 ≤ peak (8+b*(x+1)) (Game r h) :=
        (strong lo r h (bill n g x) (by omega)).trans cap
      have := Nat.mul_le_mul_right (bill n g x) (show 3 ≤ b from minPrice r h)
      rw [Nat.mul_succ b (bill n g x)]
      have lower : b ≤ b*(x+1) := Nat.le_mul_of_pos_right b (Nat.succ_pos x)
      omega
    intro m t pos has
    have cap := scheme.step (up f lo) pos has
    have fit : t+tax+(8+b*(0+1)) ≤ t+price r (h+1) := by
      rw [Nat.mul_one,Nat.add_assoc]
      exact Nat.add_le_add_left (advance r h) _
    exact cap.trans (FundingTail.peakMono _ fit)

theorem varying {q : FundingShapes.Bi} {feeFn : Nat → Nat}
    (lo : 20 ≤ n) (c : Chain F)
    (p : ∀ {X}, P X → Safe X) (s : ∀ {X}, S X → Safe X)
    (free : ∀ {A}, S A → Avoid q A)
    (keep : ∀ {X A}, P X → S A → P (box q 1 X A))
    (paid : ∀ x, 2*feeFn (diag n F x)+1 ≤ peak (8+2*feeFn x) S)
    (bigFee : ∀ x, x ≤ feeFn x)
    (fit : q.nodes.length+2+(8+2*feeFn 0) ≤ e) : Can P e (jump n F) := by
  have scheme : Scheme P S (box q 1) (1*q.nodes.length+2)
      (fun x => 8+2*feeFn x) (diag n F) := by
    refine ⟨fun a b => fee (p a) (s b),keep,?_,?_⟩
    · intro X Y A B hx hy ha hb
      exact order (p hx) (p hy) (s ha) (s hb)
        (inside (s hb) (avoid (free hb) (contains (by decide : 0<1) _)))
    intro x
    have := paid x
    have := bigFee (diag n F x)
    omega
  intro m t pos has
  have cap := scheme.step (diagUp c lo) pos has
  exact cap.trans (FundingTail.peakMono _ (by rw [Nat.one_mul,Nat.add_assoc]; exact Nat.add_le_add_left fit _))

theorem can (lo : 20 ≤ n) (base : n ≤ peak 8 Low) (r : Nat) :
    Can (Layer (2*r)) (price r 0) (family n r) := by
  induction r with
  | zero =>
    rw [Nat.mul_zero,start]
    exact fun pos has => SafeGrowth.liftLow pos has
  | succ r ih =>
    refine varying (P:=Layer (2*(r+1))) (S:=Layer (2*r+1)) (q:=mark (2*r+1)) (feeFn:=price r)
      lo (rowSound lo r) (fun h => h.1.1) (fun h => h.1.1) (fun h => h.2) keepLayer ?_ ?_ (budget r)
    · intro x
      have start : n ≤ peak 8 (Game r x) := widen (fun a => beginGame a r x) base
      have time := times ((rowSound lo r).1 x) (finite lo base ih x) lo start 2
      rw [Nat.mul_comm (price r x)] at time
      have l := big (rowSound lo r) lo x
      exact (enoughRow lo (show 20 ≤ diag n (level n r) x by omega) r x).trans
        (widen (fun a => (row a).1) time)
    intro x
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (pos r))
    unfold BoostNext.cost
    omega

theorem diagonal (lo : 20 ≤ n) (base : n ≤ peak 8 Low) :
    Can Safe 69 (super n) := by
  apply varying (S:=Reserved) (q:=R) (feeFn:=fun x => price x 0) lo (chain lo)
    (fun h => h) (fun h => h.1) (fun h => h.2)
    (fun h a => good (restricted _ (restricted _ (limited _))) h a.1)
  · intro x
    have start : n ≤ peak 8 (Layer (2*x)) := widen (fun a => beginGame a x 0) base
    have time := times ((chain lo).1 x) (can lo base x) lo start 2
    rw [Nat.mul_comm (price x 0)] at time
    have l := big (chain lo) lo x
    exact (enoughSuper lo (show 20 ≤ diag n (family n) x by omega) x).trans
      (widen (fun a => a.1) time)
  · intro x
    have h : x ≤ factor x := by
      induction x with
      | zero => exact Nat.zero_le _
      | succ x ih =>
        have := pos x
        unfold factor at *
        rw [Nat.pow_succ]
        omega
    rw [price,show BoostNext.cost 0=3 from rfl]
    omega
  rw [R,spikeSize,H,spikeSize,mark,EChain.tagSize]
  decide

theorem global (lo : 20 ≤ n) (base : n ≤ peak 8 Low) (d : Nat) :
    iterate (super n) d n ≤ peak (8+69*d) Safe :=
  times (rapidJump (chain lo) lo) (diagonal lo base) lo (SafeGrowth.start base) d

#print axioms can
#print axioms diagonal
#print axioms global
end TreeThree.DiagonalNext
