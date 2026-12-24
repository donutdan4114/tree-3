import TreeThree.StarList

/-! A preliminary play with one specified strict middle arm. After
the first move the upper arm and that middle arm occupy distinct
slots. The same play works for either order of the two extensions. -/
noncomputable section
namespace TreeThree.MixedWarm
open TreeResearch
open ProfileTrees (E)
open RayShape (node bush up chain bushSize chainSize upSize upIn)
open QuadPhase (Trio Play Match cost)
open TrioMore (Three)
open StarWarm (A B X J opening arms graft high price smallNo noSmall noStem
  noLarger more short shortSize shortPlay mapped)
variable {k : Nat} {M N D T U V W : Tree 1} {F : Tree 1 → Tree 1}

/-- D fills a single turn before growing the upper arm. F lifts the
last payloads while retaining M and avoiding the next larger star. -/
structure Kit (k : Nat) (M N D : Tree 1) (F : Tree 1 → Tree 1) : Prop where
  mh : E (A k) M
  nh : E (A k) N
  dh : E (A k) D
  ms : M.n = k+3
  ns : N.n = k+3
  ds : D.n = k+4
  bm : ¬ E (B k) M
  bn : ¬ E (B k) N
  bd : ¬ E (B k) D
  mn : ¬ E M N
  md : ¬ E M D
  fee : ∀ V, (F V).n ≤ k+2+V.n
  cancel : ∀ U V, E (F U) (F V) → E U V
  hit : ∀ V, 2 ≤ V.n → E M (F V)
  ban : ∀ V, ¬ E (A k) V → ¬ E (B k) (F V)

theorem extend (e : E U V) : E (graft k U) (graft k V) := by
  apply RayShape.align id Function.injective_id
  intro j
  cases j using Fin.cases with
  | zero => exact e
  | succ _ => exact ProfileTrees.law.refl _

theorem kitX (hk : 6 ≤ k) :
    Kit k (X k) (J k) (graft k (chain 2)) (fun V => up (graft k V)) := by
  have lo (i) (h : i ≤ 2) : ¬ E (A k) (chain i) :=
    smallNo (by rw [chainSize]; omega)
  refine ⟨upIn _,high _ _,high _ _,?_,?_,?_,StarWarm.notBX _,
    noLarger (lo _ (by decide)),noLarger (lo _ (by decide)),noStem (lo _ (by decide)),
    noStem (lo _ (by decide)),?_,?_,?_,?_⟩
  · rw [X,upSize,A,bushSize]
    omega
  · rw [J,price,chainSize]
  · rw [price,chainSize]
  · intro V
    rw [upSize,price]
    omega
  · intro U V h
    exact StarWarm.reflect (SecondLift.upCancel h)
  · intro V _
    exact RayShape.extend (high _ _)
  intro V h e
  exact noLarger h (SecondLift.branchDive (by omega) e)

theorem kitY (hk : 6 ≤ k) :
    Kit k (J k) (X k) (up (X k)) (graft k) := by
  have lo : ¬ E (A k) (chain 1) := smallNo (by rw [chainSize]; omega)
  have small : ¬ E (J k) (A k) :=
    noSmall (by rw [J,price,chainSize,A,bushSize]; omega)
  have jx : ¬ E (J k) (X k) := fun e => small (SecondLift.branchDive (by omega) e)
  refine ⟨high _ _,upIn _,ProfileTrees.law.trans (upIn _) (upIn _),?_,?_,?_,
    noLarger lo,StarWarm.notBX _,fun e => StarWarm.notBX _ (SecondLift.branchDive (by omega) e),
    jx,fun e => jx (SecondLift.branchDive (by omega) e),?_,fun _ _ h => StarWarm.reflect h,
    fun _ h => extend (RayShape.edge h),fun _ h => noLarger h⟩
  · rw [J,price,chainSize]
  · rw [X,upSize,A,bushSize]
    omega
  · rw [upSize,X,upSize,A,bushSize]
    omega
  intro V
  rw [price]
  omega

#print axioms kitX
#print axioms kitY
end TreeThree.MixedWarm
end
