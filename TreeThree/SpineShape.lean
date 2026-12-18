import TreeThree.Surplus

/-!
One row adds a green vertex with n blue leaves and a continuation.
At the bottom is a Goucher body. A comparison between equal numbers
of rows must respect each row separately, even when n is zero.
-/
namespace TreeThree.Spine
open NativeBranches FundingShapes GoucherShape GoucherSize GoucherReflect
open NativeComb (Mono)

def arms (n : Nat) (T : Bi) (i : Fin (n+1)) := if i.val < n then leaf B else T
def row (n : Nat) (T : Bi) := graft C (arms n T)

inductive Shape (k : Nat) : Nat → Bi → Prop where
  | bottom {b : Nat} {X : Mono} (pos : 0 < k+b) : Shape k 0 (body k b X)
  | step {d : Nat} {T : Bi} (n : Nat) (h : Shape k d T) : Shape k (d+1) (row n T)

variable {k d e m n : Nat} {S T : Bi}

@[simp] theorem lastArm (n : Nat) (T : Bi) : arms n T (Fin.last n) = T := by
  simp [arms]

theorem rowSize (n : Nat) (T : Bi) : (row n T).nodes.length = T.nodes.length+n+1 := by
  have sizes : (fun i : Fin n => (arms n T i.castSucc).nodes.length) =
      (fun _ : Fin n => 1) := by
    funext i
    rw [arms, Fin.coe_castSucc, if_pos i.isLt]
    rfl
  rw [row,sizeGraft,List.finRange_succ_last,List.map_append,List.map_map]
  simp only [Function.comp_def,sizes,lastArm,List.map_cons,List.map_nil]
  have ones : ((List.finRange n).map (fun _ => 1)).sum = n := by
    clear sizes
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.finRange_succ,List.map_cons,List.map_map,List.sum_cons]
      change 1 + ((List.finRange n).map (fun _ => 1)).sum = n+1
      omega
  rw [List.sum_append, ones, List.sum_cons, List.sum_nil]
  omega

theorem Shape.mark (h : Shape k d T) : FundingTail.hasB (real T) := by
  induction h with
  | bottom pos => exact bodyMark pos
  | step n _ ih =>
    apply viaChild _ _ (Fin.last n)
    rwa [lastArm]

theorem lowerArm (e : Enters (row n S) T) : Enters S T := by
  have sub := branch (k:=arms n S) (t:=C) (Fin.last n) e
  rwa [lastArm] at sub

theorem Shape.noBlue (h : Shape k d T) : ¬ Enters T (leaf B) := by
  cases h with
  | bottom _ => exact noLeaf (Nat.succ_pos _)
  | step _ _ => exact noLeaf (Nat.succ_pos _)

theorem Shape.noKid {a b : Nat} {X : Mono} (h : Shape k d T) (i : Fin (a+b+1)) :
    ¬ Enters T (kids a b X i) := by
  induction h with
  | bottom pos => exact noBodyDive pos i
  | step _ _ ih => exact fun cmp => ih (lowerArm cmp)

private theorem noRowBody {a b : Nat} {Y : Mono} (h : Shape k d S) :
    ¬ Enters (row n S) (body a b Y) := by
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨_,f,_,hit⟩|⟨i,dive⟩
  · have last := hit (Fin.last n)
    rw [lastArm] at last
    exact h.noKid _ last
  · exact h.noKid _ (lowerArm dive)

/-- Every source row consumes at least one target row. -/
theorem depth (hs : Shape k d S) (ht : Shape k e T) (cmp : Enters S T) : d ≤ e := by
  induction ht generalizing d S with
  | bottom pos =>
    cases hs with
    | bottom => exact Nat.le_refl _
    | step _ h => exact (noRowBody h cmp).elim
  | @step e T n ht ih =>
    cases hs with
    | bottom => exact Nat.zero_le _
    | @step d S m hs =>
      rcases (constructorLaw ..).mp cmp with ⟨_,f,_,hit⟩|⟨i,dive⟩
      · have last := hit (Fin.last m)
        rw [lastArm, arms] at last
        split at last
        · exact (hs.noBlue last).elim
        exact Nat.succ_le_succ (ih hs last)
      · rw [arms] at dive
        split at dive
        · exact (hs.noBlue (lowerArm dive)).elim
        exact Nat.succ_le_succ (ih hs (lowerArm dive))

/-- At equal depth there is no spare target row to skip. -/
theorem reflect (hs : Shape k d S) (ht : Shape k d T) (cmp : Enters (row m S) (row n T)) :
    m ≤ n ∧ Enters S T := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨i,dive⟩
  · have last := hit (Fin.last m)
    rw [lastArm, arms] at last
    split at last
    · exact (hs.noBlue last).elim
    exact ⟨Nat.le_of_succ_le_succ (NativeChildren.finiteInjection f inj),last⟩
  · rw [arms] at dive
    split at dive
    · exact (hs.noBlue (lowerArm dive)).elim
    have := depth (.step m hs) ht dive
    omega

#print axioms depth
#print axioms reflect
end TreeThree.Spine
