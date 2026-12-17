import TreeThree.DigitProduct

/-!
Each independent slack factor can add a single digit from 0 through n.
The input digits are at most 2*n, so a digit plus its slack never reaches
the base 3*n+1. All factors have zero score.
-/

namespace TreeThree.DigitSlack
open TreeThree.DigitProduct

/-- Joining independent groups of factors adds their scores and exponents. -/
theorem append {fs gs : List (List (Nat × Nat))} {s e : Nat} :
    Achieves (fs ++ gs) s e ↔
    ∃ a b c d, Achieves fs a b ∧ Achieves gs c d ∧ s = a+c ∧ e = b+d := by
  induction fs generalizing s e with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro h
      exact ⟨0, 0, s, e, by simp [Achieves], h, (Nat.zero_add _).symm, (Nat.zero_add _).symm⟩
    · rintro ⟨a,b,c,d,hab,hcd,rfl,rfl⟩
      rw [Achieves] at hab
      simpa [hab.1, hab.2] using hcd
  | cons f fs ih =>
    rw [List.cons_append, Achieves]
    constructor
    · rintro ⟨p,hp,t,u,h,rfl,rfl⟩
      obtain ⟨a,b,c,d,hab,hcd,rfl,rfl⟩ := ih.mp h
      exact ⟨p.1+a, p.2+b, c, d, by rw [Achieves]; exact ⟨p,hp,a,b,hab,rfl,rfl⟩,
        hcd, (Nat.add_assoc _ _ _).symm, (Nat.add_assoc _ _ _).symm⟩
    · rintro ⟨a,b,c,d,hab,hcd,rfl,rfl⟩
      rw [Achieves] at hab
      obtain ⟨p,hp,t,u,h,rfl,rfl⟩ := hab
      exact ⟨p,hp,t+c,u+d,ih.mpr ⟨t,u,c,d,h,hcd,rfl,rfl⟩,
        Nat.add_assoc _ _ _, Nat.add_assoc _ _ _⟩

/-- Little-endian positional notation. -/
def pack (b : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x + b * pack b xs

def base (n : Nat) := 3*n+1

def target (n m : Nat) := pack (base n) (List.replicate m n)

private def scale (b : Nat) (fs : List (List (Nat × Nat))) : List (List (Nat × Nat)) :=
  fs.map fun f => f.map fun p => (p.1, b*p.2)

/-- Prepending one factor shifts all previous exponents one digit to the left.
Thus factor j contributes d * (base n)^j for any d from 0 through n. -/
def slack (n : Nat) : Nat → List (List (Nat × Nat))
  | 0 => []
  | m+1 => ((List.range (n+1)).map fun d => (0,d)) :: scale (base n) (slack n m)

theorem length (n m : Nat) : (slack n m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [slack, scale, ih]

theorem size (n m : Nat) : ((slack n m).map List.length).prod = (n+1)^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [slack, List.map_cons, List.prod_cons, List.length_map, List.length_range,
      Nat.pow_succ, Nat.mul_comm (_^m), ← ih]
    simp [scale, List.map_map, Function.comp_def]

private theorem scale_iff (b : Nat) (fs : List (List (Nat × Nat))) (s e : Nat) :
    Achieves (scale b fs) s e ↔ ∃ d, Achieves fs s d ∧ e = b*d := by
  induction fs generalizing s e with
  | nil => simp [scale, Achieves]
  | cons f fs ih =>
    change Achieves ((f.map fun p => (p.1, b*p.2)) :: scale b fs) s e ↔ _
    rw [Achieves]
    constructor
    · rintro ⟨q,hq,t,u,h,rfl,rfl⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      obtain ⟨d,hd,rfl⟩ := (ih t u).mp h
      exact ⟨p.2+d, by rw [Achieves]; exact ⟨p,hp,t,d,hd,rfl,rfl⟩,
        (Nat.mul_add _ _ _).symm⟩
    · rintro ⟨d,hd,rfl⟩
      rw [Achieves] at hd
      obtain ⟨p,hp,t,u,h,rfl,rfl⟩ := hd
      exact ⟨(p.1,b*p.2), List.mem_map.mpr ⟨p,hp,rfl⟩,
        t,b*u,(ih t _).mpr ⟨u,h,rfl⟩,rfl,Nat.mul_add _ _ _⟩

theorem step (n m s e : Nat) :
    Achieves (slack n (m+1)) s e ↔
    ∃ d r, d ≤ n ∧ Achieves (slack n m) s r ∧ e = d + base n*r := by
  rw [slack, Achieves]
  constructor
  · rintro ⟨p,hp,t,u,h,rfl,rfl⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    obtain ⟨r,hr,rfl⟩ := (scale_iff _ _ _ _).mp h
    exact ⟨d,r,Nat.le_of_lt_succ (List.mem_range.mp hd),by simpa using hr,rfl⟩
  · rintro ⟨d,r,hd,hr,rfl⟩
    exact ⟨(0,d),List.mem_map.mpr ⟨d,List.mem_range.mpr (Nat.lt_succ_of_le hd),rfl⟩,
      s,base n*r,(scale_iff _ _ _ _).mpr ⟨r,hr,rfl⟩,(Nat.zero_add _).symm,rfl⟩

theorem zero {n m s e : Nat} (h : Achieves (slack n m) s e) : s = 0 := by
  induction m generalizing e with
  | zero => exact (show s = 0 ∧ e = 0 by simpa [slack, Achieves] using h).1
  | succ m ih =>
    obtain ⟨d,r,hd,hr,_⟩ := (step _ _ _ _).mp h
    exact ih hr

private theorem carry_free {n x d u r v : Nat} (hx : x ≤ 2*n) (hd : d ≤ n) :
    x + base n*u + (d + base n*r) = n + base n*v ↔ x+d = n ∧ u+r = v := by
  have small : x+d < base n := by unfold base; omega
  have ns : n < base n := by unfold base; omega
  have pos : 0 < base n := by unfold base; omega
  have rearrange : x + base n*u + (d + base n*r) = x+d + base n*(u+r) := by
    rw [Nat.mul_add]
    omega
  rw [rearrange]
  constructor
  · intro h
    have eq := congrArg (· % base n) h
    dsimp only at eq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt ns] at eq
    rw [eq] at h
    exact ⟨eq, Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel h)⟩
  · rintro ⟨eq,eq'⟩
    rw [eq,eq']

theorem correct {n : Nat} {ds : List Nat} (h : ∀ d ∈ ds, d ≤ 2*n) :
    (∃ e, Achieves (slack n ds.length) 0 e ∧ pack (base n) ds + e = target n ds.length)
      ↔ ∀ d ∈ ds, d ≤ n := by
  induction ds with
  | nil => simp [slack, Achieves, target, pack]
  | cons x xs ih =>
    have hx := h x (by simp)
    have rest := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have next : target n (xs.length+1) = n + base n * target n xs.length := by
      rw [target, List.replicate_succ, pack, target]
    rw [List.length_cons, next, pack]
    constructor
    · rintro ⟨e,he,eq⟩
      obtain ⟨d,r,hd,hr,rfl⟩ := (step _ _ _ _).mp he
      obtain ⟨eq₁,eq₂⟩ := (carry_free hx hd).mp eq
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · omega
      · exact rest.mp ⟨r,hr,eq₂⟩ v hv
    · intro all
      have xsmall := all x (by simp)
      obtain ⟨r,hr,eq⟩ := rest.mpr (fun d hd => all d (List.mem_cons_of_mem _ hd))
      have hd : n-x ≤ n := Nat.sub_le _ _
      exact ⟨n-x + base n*r, (step _ _ _ _).mpr ⟨n-x,r,hd,hr,rfl⟩,
        (carry_free hx hd).mpr ⟨by omega,eq⟩⟩

end TreeThree.DigitSlack
