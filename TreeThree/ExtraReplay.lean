import TreeThree.ExtraReflect

/-! The two guards in the spine case and both code costs in
the paired case fit the same multiplier. -/
noncomputable section
namespace TreeThree.Extra
open TreeResearch
open ProfileTrees (E)
open RayShape (node project align child bush up chain bushSize total)
open StarWarm (A B X J more fitsA leaves noSmall)
open UnaryWarm (D aSize bSize jSize dSize ad)
open UnaryCube (Spine)
open FullCode (full fullIn fullDegree spine)
open GuardPair (fork forkSize left)
open MixPair (double pack)
open ArmReplay (stem stemIn stemCancel)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open StarSpare (High)
open StarTypes (Two low pad Kit)
variable {k i j n s : Nat} {T U V W L T' U' V' W' L' : Tree 1} {x y p q : Trio}
  {c : Tree 1 → Tree 1}
local notation "Q" => (full (k+1) 3)
local notation "R" => (full (k+1) 6)
local notation "F" => (double (A k))
local notation "H" => (double R)

open StarTypes (Funded factor)
open MixedDelay (copies)
theorem Image.price (hk : 6 ≤ k) (kit : Kit (k+1) 2 c) (pay : Funded (k+1) 2 n)
    (a : Image k c x p) : cost p ≤ n*cost x+n := by
  have cap : factor (k+1) 2 ≤ n := pay.1
  have h : (k+1)*(R).n+2 ≤ n := cap
  have g : 3*(B k).n+3+(R).n ≤ n := pay.2
  have r : (A k).n ≤ (R).n := ProfileTrees.mono (first _)
  have s := Nat.mul_le_mul_right (R).n (by omega : 4 ≤ k+1)
  rw [aSize] at r
  rw [bSize] at g
  have pos : 0 < n := by omega
  cases a with
  | low l m => exact UnaryCube.Image.bound (by omega) (by rw [bushSize]; omega) (.low l m)
  | mid =>
    change (D k).n + (D k).n + (StarSpare.pack (B k) x).n ≤ _
    rw [dSize,StarSpare.packSize,bSize]
    have := Nat.le_mul_of_pos_left (cost x) pos
    omega
  | @upper W T V L U l z =>
    change L.n + U.n + (fork (B k) W).n ≤ _
    rw [forkSize,bSize,l.price,Nat.mul_add n,Nat.mul_add n]
    have w := Nat.le_mul_of_pos_left W.n pos
    cases z with
    | unary a _ =>
      rw [forkSize,MixPair.doubleSize]
      have := a.size.trans (Nat.mul_le_mul_right T.n (by omega : k+2 ≤ n))
      have := Nat.le_mul_of_pos_left V.n pos
      omega
    | rank t v =>
      rw [MixPair.doubleSize,aSize,MixPair.packSize]
      have := (kit.code T t).2.2.trans (Nat.mul_le_mul_right _ cap)
      have := (kit.code V v).2.2.trans (Nat.mul_le_mul_right _ cap)
      omega

def target (d : Nat) : Trio := ![bush (d+1),up (bush d),full d 3]

theorem code {c : Tree 1 → Tree 1} (kit : Kit leaves 2 c) :
    PrefixReplay.Code (target leaves) (ExtraWarm.Good (leaves-1)) (Image (leaves-1) c) := by
  have big : 6 ≤ leaves-1 := by decide
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x a b
    exact choose (k:=leaves-1) a b
  · intro x p g
    exact g.price big kit StarTypes.actualFunds
  · intro x p g
    exact g.legal big kit
  · intro x p y g
    exact g.separate big kit
  intro x p y q i j g
  exact g.reflect big kit

theorem delayed : PrefixReplay.Delayed (target leaves) := by
  obtain ⟨c,kit⟩ := StarTypes.kitExists (n:=2) (by decide : 3 ≤ leaves)
  exact (code kit).early ExtraWarm.actual

#print axioms Image.price
#print axioms code
#print axioms delayed
end TreeThree.Extra
end
