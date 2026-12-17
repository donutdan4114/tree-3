import OuterReserve
namespace OuterCharts
open TreeResearch FinalLines CombLevels CombChart
structure Chart (xs : List (Tree 1)) (k d : Nat) where
  tag : Tree 1 → Nat
  slots : Tree 1 → List Nat
  tags : ∀ T∈xs, tag T<k
  width : ∀ T∈xs, (slots T).length≤d
  cost : ∀ T∈xs, (slots T).sum≤T.n
  sound : ∀ S∈xs, ∀ T∈xs, tag S=tag T → CombReplay.fits (slots S) (slots T) → E S T

def pad (n : Nat) (xs : List Nat) := xs++List.replicate (n-xs.length) 0
theorem padWidth {n} (xs : List Nat) (h : xs.length≤n) : (pad n xs).length=n := by simp [pad]; omega
theorem padSum (n : Nat) (xs : List Nat) : (pad n xs).sum=xs.sum := by
  have aux (vs : List Nat) (m : Nat) : (vs++List.replicate m 0).sum=vs.sum := by
    induction vs with
    | nil => simp [List.sum_replicate_nat]
    | cons a as ih => simp only [List.cons_append,List.sum_cons,ih]
  exact aux ..
theorem unpad {xs ys : List Nat} {as bs : List Nat} (length : xs.length=ys.length)
    (h : CombReplay.fits (xs++as) (ys++bs)) : CombReplay.fits xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [CombReplay.fits]
  | cons x xs ih =>
    cases ys with
    | nil => simp at length
    | cons y ys => exact ⟨h.1,ih (by simpa using length) h.2⟩

theorem highCard {L : Nat} {xs ys : List Nat} (eq : mask L xs=mask L ys) :
    (high L xs).length=(high L ys).length := by
  have count (vs : List Nat) : (high L vs).length=((mask L vs).filter (·==0)).length := by
    induction vs with
    | nil => rfl
    | cons a bs ih => by_cases h : L<a <;> simp [high,mask,h] at ih ⊢ <;> omega
  rw [count,count,eq]

theorem highSum (L : Nat) (xs : List Nat) : (high L xs).sum≤xs.sum := by
  induction xs with
  | nil => simp [high]
  | cons a as ih => by_cases h : L<a <;> simp [high,h] at ih ⊢ <;> omega

def radix (L D : Nat) := (L+3)^D
def record (L : Nat) (xs : List Nat) := pack (L+3) (mask L xs)
theorem recordBound {L D : Nat} (xs : List Nat) (w : xs.length≤D) : record L xs<radix L D := by
  apply Nat.lt_of_lt_of_le (packSmall _ (fun _ h => by have := maskSmall h; omega))
  apply Nat.pow_le_pow_right (by omega)
  simpa [mask] using w

theorem unpack {L : Nat} {xs ys : List Nat} (eq : record L xs=record L ys) : mask L xs=mask L ys :=
  packInj _ _ (fun _ h => by have := maskSmall h; omega) (fun _ h => by have := maskSmall h; omega) eq

def label {xs k D} (c : Chart xs k D) (L : Nat) (T : Tree 1) :=
  record L (c.slots T)+radix L D*c.tag T

theorem labelSmall {xs k D} (c : Chart xs k D) (L : Nat) {T : Tree 1} (h : T∈xs) :
    label c L T<k*radix L D := by
  have digits := recordBound (L:=L) _ (c.width T h)
  have bound := Nat.mul_le_mul_left (radix L D) (show c.tag T+1≤k from c.tags T h)
  rw [Nat.mul_succ,Nat.mul_comm (radix L D) k] at bound
  unfold label; omega

theorem refined {xs k D} (c : Chart xs k D) (L d : Nat)
    (thin : ∀ T∈xs, (high L (c.slots T)).length≤d) :
    ∃ C : Chart xs (k*radix L D) d, ∀ T∈xs, (C.slots T).length=d := by
  let vec (T : Tree 1) := pad d (high L (c.slots T))
  have width (T : Tree 1) (h : T∈xs) : (vec T).length=d := padWidth _ (thin T h)
  refine ⟨⟨label c L,vec,fun _ h => labelSmall c L h,fun T h => Nat.le_of_eq (width T h),
    fun T h => ?_,?_⟩,width⟩
  · change (pad d _).sum≤_; rw [padSum]; exact Nat.le_trans (highSum ..) (c.cost T h)
  · intro S hs T ht tag fit
    have a := recordBound (L:=L) _ (c.width S hs)
    have b := recordBound (L:=L) _ (c.width T ht)
    have q := congrArg (·/radix L D) tag
    have r := congrArg (·%radix L D) tag
    simp only [label,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at r
    simp only [label,Nat.add_mul_div_left _ _ (by omega : 0<radix L D),Nat.div_eq_of_lt a,
      Nat.div_eq_of_lt b,Nat.zero_add] at q
    have maskEq := unpack r
    exact c.sound S hs T ht q (maskReconstruct maskEq (unpad (highCard maskEq) fit))

theorem labelBudget {v K D : Nat} (big : 4096≤v) (hk : K≤SortedSupply.E 4 v) (hd : D≤SortedSupply.E 4 v) :
    K*radix (4*v+256) D≤SortedSupply.E 7 v := by
  have le := SortedSupply.monoE (Nat.le_succ v) 4
  have cap := OuterReserveBudget.refined (v:=v+1) (by omega) (Nat.le_trans hk le) (Nat.le_trans hd le)
  have p : radix (4*v+256) D≤(4*(v+1)+258)^D := Nat.pow_le_pow_left (by omega) _
  have exp : v+1≤2^v := Nat.lt_two_pow_self
  exact Nat.le_trans (Nat.mul_le_mul_left K p) (Nat.le_trans cap (SortedSupply.monoE exp 6))
#print axioms refined
end OuterCharts
