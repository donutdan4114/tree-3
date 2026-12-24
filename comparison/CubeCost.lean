import CubeLine
import CubeIndex

/-! A quartic reserve covers a linear number of groups of ternary
tags. The arity-eight warm-up still pays from a linear budget. -/
noncomputable section
namespace TreeBounds.Cube
open Rose OrdinalTrees DigitClock CombClock NestedClock
open scoped Ordinal

def vault (x : ℕ) := 1000*x^4

theorem power {x : ℕ} (h : 64 ≤ x) : vault (x+1) ≤ 2^x := by
  induction x,h using Nat.le_induction with
  | base => norm_num [vault]
  | succ x h ih =>
    have u := Nat.pow_le_pow_left (show 10*(x+1+1) ≤ 11*(x+1) by omega) 4
    rw [mul_pow,mul_pow] at u
    simp only [vault] at *
    rw [pow_succ 2 x]
    omega

theorem fuel {x : ℕ} (hx : 1000 ≤ x) : vault (x+1) ≤ F 2 x := by
  rw [two_applied]
  exact (power (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))

def Allowed (gs : Groups) (x : ℕ) :=
  ∀ g∈gs, g.length ≤ x+1 ∧ PaidTags g x

theorem Allowed.mono {gs x y} (a : Allowed gs x) (le : x ≤ y) : Allowed gs y :=
  fun g h => ⟨(a g h).1.trans (by omega), (a g h).2.mono le⟩

theorem Allowed.snoc {gs x g} (a : Allowed gs x) (len : g.length ≤ x+1)
    (paid : PaidTags g x) : Allowed (gs++[g]) x := by
  intro t m
  rcases List.mem_append.mp m with p|q
  · exact a t p
  obtain rfl := List.mem_singleton.mp q
  exact ⟨len,paid⟩

def unitFee (x : ℕ) := 1+3*(7+(x+1)*(1+2*(3+x*(x+2)))+3)

theorem Allowed.estimate {gs x} (a : Allowed gs x) :
    fee gs ≤ 10 + gs.length * unitFee x := by
  induction gs with
  | nil => simp [fee]
  | cons g gs ih =>
    obtain ⟨len,paid⟩ := a g (.head _)
    have u := paid.cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)
    have c : 1+3*(overhead g+3) ≤ unitFee x := by unfold unitFee; omega
    have b := ih (fun t h => a t (.tail _ h))
    rw [fee,List.length_cons,Nat.succ_mul gs.length]
    omega

variable (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3))

theorem cover {gs x} (a : Allowed gs x) (len : gs.length ≤ x+1) (hx : 1000 ≤ x) :
    (store hi lo gs).budget [] 2 x ≤ FixedRegisters.coreCost hi lo + vault x := by
  have c := a.estimate.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)
  simp only [Output.budget,store,overhead,vault]
  unfold unitFee at c
  nlinarith only [c,hx,Nat.mul_le_mul_right x hx,Nat.mul_le_mul_right (x*x) hx,
    Nat.mul_le_mul_right (x*x*x) hx]

private theorem width {k n ws} (paid : Paid k n ws) : ∀ w∈ws,w.length=k := by
  induction paid with
  | nil => simp
  | cons len _ _ ih => exact List.forall_mem_cons.mpr ⟨len,ih⟩

theorem warm (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) {x start : ℕ} (h : 1000 ≤ x)
    (ready : FixedRegisters.coreCost hi lo + 1000*(x+10) ≤ start) :
    ∃ front : List (Tree 3), FitsFrom start front ∧ Bad front ∧
      (∀ u∈front, ∃ q, Clock q ∧ q.arity = 8 ∧ u=(carrier hi lo q).physical) ∧
      FixedRegisters.coreCost hi lo + vault x ≤ start + front.length := by
  obtain ⟨old⟩ := schedule 6 x
  let front := FixedRegisters.trees hi lo old.names
  have safe : FitsFrom start front :=
    FixedRegisters.all_fit (j:=0) hi lo h (by simpa using old.paid) (by simpa using ready)
  refine ⟨front,safe,FixedRegisters.all_bad hi lo old.paid old.descending,?_,?_⟩
  · intro u hu
    obtain ⟨w,hw,mem⟩ := List.mem_flatMap.mp hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    have len : (FixedRegisters.withTick w i).length = 8 := by
      simp [FixedRegisters.withTick,width old.paid w hw]
    exact ⟨_,octopus_clock len,len,rfl⟩
  · have f2 : F 2 x ≤ F (6:O) x := by simpa using finite_level_index (show 0 < x by omega) (by decide : 2 ≤ 6)
    have m := (fuel h).trans f2
    have bound := old.ends
    norm_num only [Nat.cast_ofNat] at bound
    unfold front
    rw [FixedRegisters.all_length]
    have g : vault x ≤ vault (x+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    omega


#print axioms warm
#print axioms cover
end TreeBounds.Cube
end
