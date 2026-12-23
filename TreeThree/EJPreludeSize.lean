import TreeThree.EJShape

/-! The complete grouped J code costs at most five vertices per
original vertex, before the top green stem is added. -/
namespace TreeThree.EJPrelude
open NativeBranches FundingShapes EJ
open EChain (amt)

private def mass {n : Nat} (f : Fin n → Bi) :=
  ((List.finRange n).map fun i => amt (f i)).sum

private theorem split {m n : Nat} (a : Fin m → Bi) (b : Fin n → Bi) :
    amt (graft C (EJ.join a b)) = 1 + (mass a + mass b) := by
  rw [amt,GoucherSize.sizeGraft]
  simp only [mass,List.finRange,List.map_ofFn,List.ofFn_add,List.map_append,List.sum_append,
    Function.comp_def,join_left,join_right,amt]

private theorem starsMass (ks : List Nat) :
    mass (stars ks) = (ks.map (· + 1)).sum := by
  have each (i : Fin ks.length) : amt (stars ks i) = ks.get i + 1 :=
    EChain.rawStar _
  unfold mass
  simp only [each]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem costs {α : Type} (f g : α → Nat) (h : ∀ i, f i ≤ 5 * g i) (L : List α) :
    (L.map f).sum ≤ 5*(L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have l := h a
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem auxMass (m : Nat) (ks : List Nat) :
    mass (aux m ks) ≤ 4 + 5 * mass (stars ks) := by
  rw [starsMass]
  have cost := costs (α:=Nat) (· + 3) (· + 1) (by intro i; dsimp only; omega) ks
  have b : (leaf B).nodes.length = 1 := rfl
  have c : (leaf C).nodes.length = 1 := rfl
  by_cases p : 0 < ks.length
  · by_cases z : m=0
    · simp [mass,aux,extra,p,z,List.finRange,List.ofFn_succ,amt,packSize,b,c]
      split_ifs <;> omega
    simp [mass,aux,extra,p,z,List.finRange,List.ofFn_succ,amt,packSize,b,c]
    omega
  have n : extra m ks ≤ 3 := by rw [extra,if_neg p]; split_ifs <;> omega
  simp only [mass,aux,if_neg p,amt,c,List.map_const',List.sum_replicate_nat,
    List.length_finRange,Nat.mul_one]
  omega

theorem buildCost (x : Old) : amt (build x) ≤ 5 * amt (source x) := by
  induction x with
  | @node m ks xs ih =>
    have bound : mass (fun i => build (xs i)) ≤ 5 * mass (fun i => source (xs i)) :=
      costs (fun i => amt (build (xs i))) (fun i => amt (source (xs i))) ih (List.finRange m)
    rw [build,source,split,split]
    have := auxMass m ks
    omega

theorem buildSize (x : Old) :
    (build x).nodes.length ≤ 5 * (source x).nodes.length + 1 :=
  Nat.le.step (buildCost x)

#print axioms buildCost
#print axioms buildSize
end TreeThree.EJPrelude
