import TreeThree.GuardSweep

/-! With k guarded branches, the differences of consecutive heights
supply k independently resettable counters. The prefix fixes the first
i heights and a common lower bound on the remaining ones. -/
namespace TreeThree.Guard
open GoucherRuns Band
open MarkerGrowth (iterate)

structure Prefix where
  h : Nat → Nat
  top : Nat
  le : ∀ j, h j ≤ top

def Prefix.push (p : Prefix) (i b : Nat) : Prefix where
  h j := if j<i then p.h j else p.top+b
  top := p.top+b
  le j := by split; exact (p.le _).trans (Nat.le_add_right _ _); exact Nat.le_refl _

def Fits (k i : Nat) (p : Prefix) (u : Tag) :=
  u.k=k ∧ (∀ j, j<i → u.height j=p.h j) ∧ (∀ j, i≤j → j<k → p.top ≤ u.height j)

def Range (k i : Nat) (p : Prefix) (b : Nat) (u : Tag) :=
  Fits k i p u ∧ u.height i ≤ p.top+b

variable {k i n b x t : Nat} {p : Prefix} {u v : Tag}

private theorem atCut (s : Fits k (i+1) (p.push i b) u) :
    u.height i = p.top+b := by
  rw [s.2.1 i (Nat.lt_succ_self _)]
  simp [Prefix.push]

private theorem suffix (s : Fits k (i+1) (p.push i b) u) (j : Nat) (ij : i≤j) (lt : j<k) :
    p.top+b ≤ u.height j := by
  rcases Nat.eq_or_lt_of_le ij with rfl|h
  · exact (atCut s).ge
  exact s.2.2 j h lt

private theorem forget (s : Fits k (i+1) (p.push i b) u) : Range k i p b u := by
  refine ⟨⟨s.1,?_,?_⟩,(atCut s).le⟩
  · intro j lt
    rw [s.2.1 j (by omega)]
    simp [Prefix.push,lt]
  · intro j ij lt
    exact (Nat.le_add_right _ _).trans (suffix s j ij lt)

private theorem separate (lt : i<k) (s : Fits k (i+1) (p.push i (b+1)) u)
    (r : Range k i p b v) : ¬u.Leq v := by
  intro cmp
  have us := s.1
  have vs := r.1.1
  have low : ∀ j, j≤i → v.height j ≤ p.top+b := by
    intro j ij
    rcases Nat.eq_or_lt_of_le ij with rfl|h
    · exact r.2
    rw [r.1.2.1 j h]
    exact (p.le j).trans (Nat.le_add_right _ _)
  have hit := cmp.2 (us.trans vs.symm) i (by omega) (p.top+(b+1)) (p.top+b)
    (fun j ij hj => suffix s j ij (by omega)) low
  omega

private theorem tagged (two : 2 ≤ k) (lo : 16 ≤ x) (le : k ≤ x)
    (cap : p.top ≤ k*x) (fit : 2*weak x ≤ t) :
    Play (Tagged (Fits k k p)) t (2*weak (wave 0 x)) := by
  let u : Tag := ⟨k,p.h,k*x,two,fun j => (p.le j).trans cap⟩
  have valid : Fits k k p u := ⟨rfl,fun _ _ => rfl,fun _ _ _ => by omega⟩
  have enough : 4*(x*x)+u.fee ≤ t := (room lo le).trans fit
  exact one valid (by omega) (plain lo (by omega))

private def Level (k n : Nat) := ∀ (i : Nat) (p : Prefix) (x t : Nat), i+n=k →
    16 ≤ x → k ≤ x → p.top ≤ i*x → 2*weak x ≤ t →
    Play (Tagged (Fits k i p)) t (2*weak (wave n x))

private theorem countdown (layer : Level k n) (idx : i+(n+1)=k)
    (lo : 16 ≤ x) (le : k ≤ x) (cap : p.top ≤ i*x) (fit : 2*weak x ≤ t) (start : b≤x) :
    Play (Tagged (Range k i p b)) t (2*weak (iterate (wave n) (b+1) x)) := by
  induction b generalizing x t with
  | zero =>
    have first := layer (i+1) (p.push i 0) x t (by omega) lo le (by
      change p.top+0 ≤ _
      rw [Nat.succ_mul]
      omega) fit
    exact first.weaken (widen forget) (Nat.le_refl _)
  | succ b ih =>
    have first := layer (i+1) (p.push i (b+1)) x t (by omega) lo le (by
      change p.top+(b+1) ≤ _
      rw [Nat.succ_mul]
      omega) fit
    have more := waveGain n x (by omega)
    have next := ih (x:=wave n x) (t:=t+2*weak (wave n x)) (lo.trans more) (le.trans more)
      (cap.trans (Nat.mul_le_mul_left i more)) (by omega) (by omega)
    exact chain first next forget (fun s => ⟨s.1,by have := s.2; omega⟩) (separate (by omega))

private theorem levels (two : 2 ≤ k) (n : Nat) : Level k n := by
  induction n with
  | zero =>
    intro i p x t idx lo le cap fit
    rw [Nat.add_zero] at idx
    subst i
    exact tagged two lo le cap fit
  | succ n ih =>
    intro i p x t idx lo le cap fit
    exact (countdown ih idx lo le cap fit (Nat.le_refl _)).weaken
      (widen (fun h => h.1)) (Nat.le_refl _)

theorem wavePlay (two : 2 ≤ k) (lo : 16 ≤ x) (le : k ≤ x) (fit : 2*weak x ≤ t) :
    Play (Tagged (fun u => u.k=k)) t (2*weak (wave k x)) := by
  let p : Prefix := ⟨fun _ => 0,0,fun _ => Nat.le_refl _⟩
  have h := levels two k 0 p x t (by omega) lo le (Nat.zero_le _) fit
  exact h.weaken (widen (fun s => s.1)) (Nat.le_refl _)

#print axioms separate
#print axioms wavePlay
end TreeThree.Guard
