import TreeThree.FanCommon

/-! The uniform avoidance code and the allowance needed for its replay. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open NativeComb (Mono leaf ident compose leafAt push)
open NativeBranches (graft real Enters constructorLaw)
open NativeAddresses (present)
open CompilerMarkers (marker pair pairKids enterChild embSize)
open MarkerRank (stem unary)
open BinSaturation (packed)
variable {n m d j k h : Nat} {S T U V : Mono} {f : Fin m → Mono}

def Branch (X : Mono) := ∃ m ≥ 2, ∃ f : Fin m → Mono, X = graft 0 f
def Domain (d : Nat) (P X : Mono) :=
  ¬ Enters (marker (d+1) 1) X ∧ ¬ Enters P X

def rate (h : Nat) := BinaryFunding.q (10*h)

def Codes (d j h : Nat) (P : Mono) : Prop :=
  ∃ F : Mono → Mono,
    (∀ X, Domain d P X → Low d (j-1) (F X) ∧ Enters (D d 1) (F X) ∧
      Branch (F X) ∧ (F X).nodes.length ≤ rate h * X.nodes.length) ∧
    ∀ X Y, Domain d P X → Domain d P Y → Enters (F X) (F Y) → Enters X Y

def Compilation (d j : Nat) : Prop :=
  ∀ h, 1000*d ≤ h → ∀ P : Mono, P.nodes.length ≤ h → Low d (j-1) P → Codes d j h P

theorem rateRoom (big : 4096 ≤ h) :
    rate h*(h+2) + 5 < CombReplay.tower (h/2+1) := by
  have index := TowerResidues.grow (h/16)
  have lin := CombBudget.linear h big
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show h/16 ≤ CombReplay.tower (h/16) by omega)
  have base : 10*h ≤ CombReplay.tower (h/16+1) := by
    change _ ≤ 2^(CombReplay.tower (h/16))
    omega
  have pay := (Nat.mul_le_mul_left (rate h) (show h+2 ≤ 10*h+2 by omega)).trans
    (BinaryFunding.supplyPays (by omega))
  have grow := OuterReserveBudget.baseLE 12 (10*h)
  have a := OuterReserveBudget.expLinear (show 4096 ≤ SortedSupply.E 12 (10*h) by omega)
  apply Nat.lt_of_lt_of_le _ (CombBudget.mono (by omega : h/16+1+13 ≤ h/2+1))
  apply Nat.lt_of_lt_of_le _ (OuterReserveBudget.levels base 13)
  rw [show 13=12+1 by decide,SortedSupply.expStep 12]
  omega

theorem peel {X Y : Mono} (w : Branch X) (e : Enters X (stem k Y)) : Enters X Y := by
  obtain ⟨m,hm,f,rfl⟩ := w
  induction k with
  | zero => exact e
  | succ k ih =>
    obtain ⟨i,u⟩ := NativeBranches.forcedDive 0 0 f (fun _ : Fin 1 => stem k Y)
      (by omega) e
    exact ih u

theorem Low.up (a : Low d (j-1) T) (hj : 2 ≤ j) : Low d j T := by
  refine ⟨a.1,fun l e => a.2 (by omega) (compose (dMono (by omega)) e)⟩

theorem Low.pad (a : Low d j T) (hd : 7 ≤ d) (i : Nat) : Low d j (stem i T) :=
  ⟨fun e => a.1 (peel ⟨d+1,by omega,_,rfl⟩ e),
   fun l e => a.2 l (peel ⟨d,by omega,_,rfl⟩ e)⟩

theorem allowed (hj : 2 ≤ j) (le : j ≤ d)
    (a : Low d (j-1) T) (p : Enters (D d 1) T) :
    classAt d j (real T) ∧ below d j (real T) := by
  refine ⟨⟨dive (back _) (a.up hj),compose p (own _)⟩,?_⟩
  intro e
  have z := a.2 (by omega)
  rw [Nat.sub_add_cancel (by omega)] at z
  exact z (compose e (back _))

#print axioms rateRoom
#print axioms peel
#print axioms Low.up
#print axioms Low.pad
#print axioms allowed
end TreeThree.FanCut
end
