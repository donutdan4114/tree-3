import TreeThree.FanFrameSize
import TreeThree.FanPartition

/-! Charge the header, fillers and row overhead to the old root.
The two arrays together charge each old child exactly once. -/
namespace TreeThree.FanCut
open NativeComb (Mono leaf)
open NativeBranches (graft)
variable {m n r d k h : Nat} {p : Fin m → Mono} {f : Fin n → Mono}
    {R : Fin r → Option (Fin n)} {L : Fin d → Option (Fin m × Fin n)}
    {W : Fin d → Fin d × Mono} {G : Fin r → Mono} {X A B C : Mono}

theorem codingPrice (s : Served p f r d R L) (rk : r ≤ k) (kd : k ≤ d)
    (sz : (graft 0 f).nodes.length ≤ X.nodes.length)
    (rest : 1+d*C.nodes.length+d+d+(d+2)^2*(A.nodes.length+B.nodes.length+1)*10 ≤ rate h)
    (rg : ∀ a, R a = none → G a = C)
    (rs : ∀ a i, R a = some i → (G a).nodes.length ≤ rate h * (f i).nodes.length)
    (lg : ∀ b, L b = none → (W b).2 = leaf)
    (ls : ∀ b k i, L b = some (k,i) → (W b).2.nodes.length ≤ rate h * (f i).nodes.length) :
    (frame k G (header d A B W)).nodes.length ≤ rate h * X.nodes.length := by
  let bill (i : Fin n) := rate h * (f i).nodes.length
  have high : ∑ a, (G a).nodes.length ≤ ∑ a, ((R a).elim 0 bill + C.nodes.length) := by
    apply Finset.sum_le_sum
    intro a _
    cases e : R a with
    | none => simp [rg a e]
    | some i => exact Nat.le_add_right_of_le (rs a i e)
  have low : ∑ b, (W b).2.nodes.length ≤ ∑ b, ((L b).elim 0 (fun x => bill x.2) + 1) := by
    apply Finset.sum_le_sum
    intro b _
    cases e : L b with
    | none => rw [lg b e]; exact le_rfl
    | some x => exact Nat.le_add_right_of_le (ls b x.1 x.2 e)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] at high low
  have children : (∑ a, (R a).elim 0 bill) + (∑ b, (L b).elim 0 (fun x => bill x.2)) =
      rate h * ∑ i, (f i).nodes.length := by
    rw [s.cost bill,Finset.mul_sum]
  have total := Nat.mul_le_mul_left (rate h) sz
  rw [price,Nat.mul_add,Nat.mul_one] at total
  have fillers := Nat.mul_le_mul_right C.nodes.length (rk.trans kd)
  have list := headerSize d A B W
  have rowBound := frameSize rk G (header d A B W)
  omega

#print axioms codingPrice
end TreeThree.FanCut
