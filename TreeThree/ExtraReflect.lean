import TreeThree.ExtraImage

/-! Force the upper arm, then compare the two middle slots.
The packed triple and the two-arm images cannot cross. -/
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

private theorem packBack (m : ∀ i, ¬ E (B k) (y i))
    (h : E (stem (StarSpare.pack (B k) x) i) (stem (StarSpare.pack (B k) y) j)) : Match x y := by
  have l := ProfileTrees.law.trans (stemIn _ _) h
  clear h
  induction j with
  | zero => exact StarSpare.unpack m l
  | succ j ih => exact ih (SecondLift.branchDive (by decide : 2 ≤ 4) l)

theorem rankMiss (hk : 6 ≤ k) : ¬ E R (D k) := by
  have z : (D k).n < (F).n := by rw [dSize,MixPair.doubleSize,aSize]; omega
  exact noSmall (z.trans_le (ProfileTrees.mono (splitIn hk)))

theorem Image.reflect (hk : 6 ≤ k) (kit : Kit (k+1) 2 c) (a : Image k c x p)
    (b : Image k c y q) (e : Match (pad p i) (pad q j)) : Match x y := by
  cases a with
  | @low T U V l m =>
    have big := (StarTypes.lowFacts m (B k) U V i).2.map e
    cases b with
    | low r n => exact StarTypes.lowCompare (fitsA k) n l r e
    | mid => exact ((middle hk _ _).few big).elim
    | upper _ z => exact ((z.one hk kit _ _).few big).elim
  | mid =>
    have h := middle hk x i
    cases b with
    | low _ n => exact ((StarTypes.lowFacts n _ _ _ _).1 (h.1.map e)).elim
    | mid n => exact packBack n (h.project (middle hk _ _) e).1
    | upper _ z =>
      have bad := (z.first hk).2.2.2
      rcases (h.project (z.one hk kit _ _) e).2 with l|l
      · exact (bad l.1).elim
      exact (bad l.2).elim
  | @upper W T V L U l z =>
    have h := z.one hk kit W i
    cases b with
    | low _ n => exact ((StarTypes.lowFacts n _ _ _ _).1 (h.1.map e)).elim
    | mid =>
      have bad : ¬ E U (D k) := fun g =>
        rankMiss hk (ProfileTrees.law.trans (z.second hk kit).1 g)
      rcases (h.project (middle hk _ _) e).2 with m|m <;> exact (bad m.2).elim
    | upper r t =>
      obtain ⟨w,d⟩ := h.project (t.one hk kit _ _) e
      apply l.wrap r (stemCancel w)
      rcases d with m|m
      · exact z.back kit t m.1 m.2
      exact (t.ban hk (ProfileTrees.law.trans (z.second hk kit).1 m.2)).elim

open TrioMore (Three)
theorem Image.legal (hk : 6 ≤ k) (kit : Kit (k+1) 2 c) (a : Image k c x p)
    (ok : Three x) : Three p := by
  have high {u} (all : High (A k) u) : Three u :=
    fun i => (show 3 ≤ (A k).n by rw [aSize]; omega).trans (ProfileTrees.mono (all i))
  cases a with
  | low g m => exact UnaryCube.Image.legal (by omega) (.low g m) ok
  | mid => exact high (u:=allMid k x) (middle hk x 0).1
  | upper _ z => exact high (z.one hk kit _ 0).1

#print axioms rankMiss
#print axioms Image.reflect
#print axioms Image.legal
end TreeThree.Extra
end
