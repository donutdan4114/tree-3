import TreeThree.JointKit

/-! Recover the image type, force the exceptional slot, and
remove padding before recovering the original triple. -/
noncomputable section
namespace TreeThree.JointPack
open TreeResearch
open ProfileTrees (E)
open RayShape (node project child bush bushSize up)
open StarWarm (A B J X fitsA leaves noSmall)
open UnaryWarm (aSize bSize jSize)
open GuardPair (fork forkSize left right)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open StarSpare (High pack)
open StarTypes (Two low)
open Slot (HighOne)
open JointWarm (Good CodeWith)
open TrioMore (Three)
variable {k i j n : Nat} {T U V W L M P T' U' V' W' : Tree 1} {x y p q z : Trio}
  {I : Trio → Tree 1 → Prop}

open ArmReplay (stem stemIn)
open StarTypes (pad)
open MixedDelay (copies)

private theorem strip (kit : Kit k P z I) (a : I x T) (h : E (stem T i) (stem U j)) :
    E T U := by
  have e := ProfileTrees.law.trans (stemIn _ _) h
  clear h
  induction j with
  | zero => exact e
  | succ j ih => exact ih (kit.branch a e)

theorem Kit.reflect (hk : 6 ≤ k) (kit : Kit k P z I)
    (a : Image k I x p) (b : Image k I y q) (e : Match (pad p i) (pad q j)) : Match x y := by
  cases a with
  | @low T U V l m =>
    have big := (StarTypes.lowFacts m (B k) U V i).2.map e
    cases b with
    | low h n => exact StarTypes.lowCompare (fitsA _) n l h e
    | raw _ r s t u => exact ((padded hk r s t u j).few big).elim
    | single d =>
      exact ((((kit.box d).extend hk j).one hk).few (big.map (turn _ _ _).1)).elim
  | raw l r s t u =>
    have first := padded hk r s t u i
    cases b with
    | low _ h => exact ((StarTypes.lowFacts h _ _ _ _).1 (first.all.map e)).elim
    | raw h _ _ n _ => exact StarTypes.lowCompare (ProfileTrees.law.refl _) n l h e
    | single _ => exact (first.noBox _ (TrioNext.law.trans e (turn _ _ _).1)).elim
  | @single T d =>
    have first := (kit.box d).extend hk i
    have g := TrioNext.law.trans (turn k T i).2 e
    cases b with
    | low _ h => exact ((StarTypes.lowFacts h _ _ _ _).1 ((first.one hk).1.map g)).elim
    | raw _ r s t u => exact ((padded hk r s t u j).miss (first.mark.map g)).elim
    | single v =>
      have h := first.compare hk ((kit.box v).extend hk j)
        (TrioNext.law.trans g (turn _ _ _).1)
      exact kit.back d v (strip kit d h)

theorem Kit.separate (hk : 6 ≤ k) (kit : Kit k P z I)
    (a : Image k I x p) (h : Good k y) (i) : ¬ Match y (pad p i) := by
  intro e
  cases a with
  | low _ m => exact (StarTypes.lowFacts m _ _ _ _).1 (h.1.map e)
  | raw _ r s t u =>
    have l := padded hk r s t u i
    rcases h.2 with g|⟨g,_⟩
    · exact l.few (g.map e)
    exact l.miss (Marked.map g e)
  | single d => exact ((kit.box d).extend hk i).sep hk h (TrioNext.law.trans e (turn _ _ _).1)

theorem Kit.legal (hk : 6 ≤ k) (kit : Kit k P z I)
    (a : Image k I x p) (ok : Three x) : Three p := by
  have high {u} (all : High (A k) u) : Three u :=
    fun i => (show 3 ≤ (A k).n by rw [aSize]; omega).trans (ProfileTrees.mono (all i))
  cases a with
  | low g m => exact UnaryCube.Image.legal (by omega) (.low g m) ok
  | raw _ r s t u => exact high (raw hk r s t u).all
  | @single T d => exact high (((kit.box d).one hk).1.map (turn k T 0).2)

theorem Kit.bound (small : 2*(k+3)+2 ≤ copies) (kit : Kit k P z I)
    (a : Image k I x p) : cost p ≤ copies * cost x + copies := by
  have bound {S T U V : Tree 1} (l : Both x ![T,U,V]) (s : S.n = k+3) :
      cost (low S T U V) ≤ copies * cost x + copies := by
    have := Nat.le_mul_of_pos_left (cost x) MixedDelay.positive
    change T.n + (fork S U).n + (fork S V).n ≤ _
    rw [forkSize,forkSize,s]
    have := l.price
    omega
  cases a with
  | low g _ => exact bound g (bSize k)
  | raw g _ _ _ _ => exact bound g (jSize k)
  | @single T d =>
    have h := kit.price d
    change (J k).n + T.n + (B k).n ≤ _ at h
    change (J k).n + (B k).n + T.n ≤ _
    omega
#print axioms Kit.reflect
#print axioms Kit.separate
#print axioms Kit.legal
#print axioms Kit.bound
end TreeThree.JointPack
end
