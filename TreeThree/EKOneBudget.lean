import TreeThree.EKOneCases

namespace TreeThree.EKOne
open NativeBranches FundingShapes EJ
open EChain (amt)
open Opening (after)
open OpeningHC (E₀)
open Small (hit)
open BinaryNative (top)

theorem forkSize (x y : Bi) :
    amt (fork C x y) = 1 + amt x + amt y := by
  rw [amt,fork,GoucherSize.sizeGraft]
  simp [List.finRange,List.ofFn_succ,amt,Nat.add_assoc]

theorem bendSize (n : Nat) (x : Bi) : amt (bend n x) = n+2+amt x := by
  rw [bend,forkSize,line,amt,EChain.stemSize]
  omega

def cost {n : Nat} (xs : Fin n → Bi) := ((List.finRange n).map (fun i => amt (xs i))).sum

private theorem mass {m n : Nat} (x : Fin m → Bi) (y : Fin n → Bi) :
    amt (graft C (join x y)) = 1 + (cost x + cost y) := by
  rw [amt,GoucherSize.sizeGraft]
  simp only [cost,List.finRange,List.map_ofFn,List.ofFn_add,List.map_append,List.sum_append,
    Function.comp_def,join_left,join_right,amt]

theorem stops (ks : List Nat) : amt (stopTree ks) = 1 + cost (stars ks) := by
  rw [stopTree,mass]
  simp [cost,List.finRange]

theorem steps (ks : List Nat) (t : Bi) : amt (stepTree ks t) = 1 + (amt t + cost (stars ks)) := by
  rw [stepTree,mass]
  simp [cost,List.finRange,List.ofFn_succ]

theorem amount (ks : List Nat) : amt (terminal ks) = 4 + cost (stars ks) + ks.length := by
  rw [terminal,arms,mass]
  have part : cost (fun i => line (ks.get i + 1)) = cost (stars ks) + ks.length := by
    have pt (i : Fin ks.length) : amt (line (ks.get i + 1)) = amt (stars ks i)+1 := by
      have base : amt (stars ks i) = ks.get i + 1 := EChain.rawStar _
      rw [base,line,amt,EChain.stemSize]
    simp only [cost,pt,List.sum_map_add,List.map_const',List.sum_replicate_nat,
      List.length_finRange,Nat.mul_one]
  have other : cost (fun _ : Fin 3 => leaf C) = 3 := rfl
  rw [part,other]
  omega

private theorem pay (ks : List Nat) : ks.length ≤ cost (stars ks) := by
  have pt (i : Fin ks.length) : amt (stars ks i) = ks.get i + 1 := EChain.rawStar _
  simp only [cost,pt,List.sum_map_add,List.map_const',List.sum_replicate_nat,
    List.length_finRange,Nat.mul_one]
  omega

theorem payloadCost (s : Chain) : amt (payload s) + 1 ≤ 7 * amt (read s) := by
  induction s with
  | stop ks =>
    rw [payload,bendSize,amount,read,stops]
    have := pay ks
    omega
  | more ks _ s ih =>
    rw [payload,bendSize,read,steps]
    have := pay ks
    omega

theorem budget (r : Record) : amt (data r) + 1 ≤ 7 * amt (expand r) := by
  cases r with
  | pure k =>
    have a : amt (EChain.star k) = k+1 := EChain.rawStar _
    have b : cost (stars [k]) = k+1 := by
      have pt (i : Fin [k].length) : amt (stars [k] i) = [k].get i + 1 := EChain.rawStar _
      simp only [cost,pt]
      rfl
    rw [data,amount,expand,a,b,List.length_cons,List.length_nil]
    omega
  | mixed s => exact payloadCost s

theorem packageSize (d : Nat) (r : Record) : amt (package d r) = 1 + amt (data r) + d := by
  rw [package,unary,amt,GoucherSize.sizeGraft]
  simp [List.finRange,List.ofFn_succ,padded,amt,Nat.add_assoc]

theorem guardedSize (d : Nat) (x : EChain.Obj) :
    amt (guarded d x) = 2 + amt (EChain.encode false 0 x) + d := by
  rw [guarded,amt,padded]
  change amt (fork C _ _) + _ = _
  rw [forkSize,show amt (leaf C) = 1 from rfl]
  omega

theorem guardBudget {T : Small.Bi} (ht : after hit E₀ T) (d : Nat) :
    amt (guarded d (EChain.view (top T))) ≤ 7 * T.n + d := by
  rw [guardedSize]
  have h := (EChain.fee (EChain.view (top T))).1
  have e : amt (EChain.raw (EChain.view (top T))) = T.n := EChain.rawSize ht
  have := T.nonempty
  omega

end TreeThree.EKOne
