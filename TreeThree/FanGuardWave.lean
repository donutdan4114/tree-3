import TreeThree.FanGuardGrowth

/-! A fixed number of guards at the current width. All the narrower
guards are available in every play, even when the height differences
at this width have already been set. -/
namespace TreeThree.FanGuard
open GoucherRuns Band
open Guard (Tag Prefix Fits Range)
open MarkerGrowth (iterate)

def Paid (d : Nat) := ∀ {x t : Nat}, 20≤x → d≤x → budget d x≤t →
    Play (Limit d) t (2*weak (power d x))

variable {d k i n b x t : Nat} {p : Prefix} {u v : Tag}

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

private theorem tagged (funded : Paid d) (two : 2 ≤ k) (lo : 20 ≤ x) (le : k ≤ x)
    (dep : d+1 ≤ x) (cap : p.top ≤ k*x) (fit : budget (d+1) x ≤ t) :
    Play (Tagged d (Fits k k p)) t (2*weak (wave (power d) 0 x)) := by
  let u : Tag := ⟨k,p.h,k*x,two,fun j => (p.le j).trans cap⟩
  have valid : Fits k k p u := ⟨rfl,fun _ _ => rfl,fun _ _ _ => by omega⟩
  have enough : budget d x + fee d u ≤ t := (stack (by omega : d≤x) le).trans fit
  exact one valid (by omega) (funded lo (by omega) (by omega))

private def Level (d k n : Nat) := ∀ (i : Nat) (p : Prefix) (x t : Nat), i+n=k →
    20 ≤ x → k ≤ x → d+1 ≤ x → p.top ≤ i*x → budget (d+1) x ≤ t →
    Play (Tagged d (Fits k i p)) t (2*weak (wave (power d) n x))

private theorem countdown (layer : Level d k n) (idx : i+(n+1)=k)
    (lo : 20 ≤ x) (le : k ≤ x) (dep : d+1 ≤ x) (cap : p.top ≤ i*x)
    (fit : budget (d+1) x ≤ t) (start : b≤x) :
    Play (Tagged d (Range k i p b)) t (2*weak (iterate (wave (power d) n) (b+1) x)) := by
  induction b generalizing x t with
  | zero =>
    have first := layer (i+1) (p.push i 0) x t (by omega) lo le dep (by
      change p.top+0 ≤ _
      rw [Nat.succ_mul]
      omega) fit
    exact first.weaken (widen forget) (Nat.le_refl _)
  | succ b ih =>
    have first := layer (i+1) (p.push i (b+1)) x t (by omega) lo le dep (by
      change p.top+(b+1) ≤ _
      rw [Nat.succ_mul]
      omega) fit
    have more := waveRise (powerRise d) n x (by omega)
    have funds := room (lo.trans more) (dep.trans more)
    have next := ih (x:=wave (power d) n x) (t:=t+2*weak (wave (power d) n x)) (lo.trans more)
      (le.trans more) (dep.trans more) (cap.trans (Nat.mul_le_mul_left i more))
      (by omega) (by omega)
    exact chain first next forget (fun s => ⟨s.1,by have := s.2; omega⟩) (separate (by omega))

private theorem levels (funded : Paid d) (two : 2 ≤ k) (n : Nat) : Level d k n := by
  induction n with
  | zero =>
    intro i p x t idx lo le dep cap fit
    rw [Nat.add_zero] at idx
    subst i
    exact tagged funded two lo le dep cap fit
  | succ n ih =>
    intro i p x t idx lo le dep cap fit
    exact (countdown ih idx lo le dep cap fit (Nat.le_refl _)).weaken
      (widen (fun h => h.1)) (Nat.le_refl _)

theorem wavePlay (funded : Paid d) (two : 2 ≤ k) (lo : 20 ≤ x) (le : k ≤ x)
    (dep : d+1 ≤ x) (fit : budget (d+1) x ≤ t) :
    Play (Tagged d (fun u => u.k=k)) t (2*weak (wave (power d) k x)) := by
  let p : Prefix := ⟨fun _ => 0,0,fun _ => Nat.le_refl _⟩
  have h := levels funded two k 0 p x t (by omega) lo le dep (Nat.zero_le _) fit
  exact h.weaken (widen (fun s => s.1)) (Nat.le_refl _)

#print axioms wavePlay
end TreeThree.FanGuard
