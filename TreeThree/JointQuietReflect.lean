import TreeThree.JointQuietOne

/-! Within the high images, the upper arm is fixed. The whole-triple
case has both other arms just above C. The raw case has a middle
arm missing C and the packed-pair case contains C in both arms. -/
noncomputable section
namespace TreeThree.JointQuiet
open TreeResearch
open ProfileTrees (E)
open RayShape (child up upIn upSize)
open QuadPhase (Trio Match cost)
open StarWarm (A B J fitsA noSmall)
open GuardPair (fork left right forkSize)
open StarTypes (Two low)
open UnaryWarm (Quiet aSize bSize jSize)
open StarSpare (High)
open MixOrder (Both)
open MixPair (pack double)
open Slot (HighOne)
open TrioMore (Three)
variable {k n : Nat} {P C V L T U W T' U' W' Z : Tree 1} {x y p q : Trio}
local notation "F" => (pack (B k) (J k) L)
local notation "G" => (pack (J k) C V)
local notation "H" => (double G)

private theorem priceG (k : Nat) (C V) :
    (up C).n < (pack (J k) C V).n := by
  rw [upSize,MixPair.packSize]
  have := V.nonempty
  omega

private theorem rawHit : E C (fork H U) :=
  ProfileTrees.law.trans (contains (J k) C V).2.1
    (ProfileTrees.law.trans (left _ _) (left _ _))

private theorem rawLarge : (up C).n < (fork H U).n := by
  rw [forkSize,MixPair.doubleSize]
  have := priceG k C V
  omega

private theorem pairedLarge : (up C).n < (pack G T U).n := by
  rw [MixPair.packSize]
  have := priceG k C V
  omega

private theorem small (C) : ¬ E (up C) C := noSmall (by rw [upSize]; omega)

private theorem rawMiss (m : ¬ E C T) : ¬ E (up C) T :=
  fun e => m (ProfileTrees.law.trans (upIn _) e)

private theorem pairedHit : E C (pack G T U) :=
  ProfileTrees.law.trans (contains (J k) C V).2.1 (contains G T U).1

theorem Image.reflect (a : Params k C V) (g : Image k C V L x p)
    (h : Image k C V L y q) (e : Match p q) : Match x y := by
  cases g with
  | @low T U W b m =>
    have big := (lowFacts m U W).2.map e
    cases h with
    | low d n => exact StarTypes.lowCompare (j:=0) (k:=0) (fitsA _) n b d e
    | whole => exact ((wholeOne a.big a.high a.quiet L _).few big).elim
    | raw _ r t _ u => exact ((rawOne a r t u _).few big).elim
    | pair _ t u _ _ => exact ((pairOne a t u _).few big).elim
  | whole =>
    have l := wholeOne a.big a.high a.quiet L x
    cases h with
    | low _ n => exact ((lowFacts n _ _).1 (l.1.map e)).elim
    | whole m => exact StarSpare.unpack m (l.project (wholeOne a.big a.high a.quiet L y) e).1
    | raw _ r t n u =>
      rcases (l.project (rawOne a r t u _) e).2 with ⟨v,_⟩|⟨_,v⟩ <;>
        exact (rawMiss n v).elim
    | pair _ t u _ _ =>
      rcases (l.project (pairOne a t u _) e).2 with ⟨v,_⟩|⟨_,v⟩ <;>
        exact (small C v).elim
  | @raw W T U b r t _ u =>
    have l := rawOne a r t u W
    have no := noSmall (rawLarge (k:=k) (C:=C) (V:=V) (U:=U))
    cases h with
    | low _ n => exact ((lowFacts n _ _).1 (l.1.map e)).elim
    | whole =>
      rcases (l.project (wholeOne a.big a.high a.quiet L _) e).2 with ⟨_,v⟩|⟨_,v⟩ <;>
        exact (no v).elim
    | raw d r' t' m u' =>
      obtain ⟨z,w⟩ := l.project (rawOne a r' t' u' _) e
      apply b.wrap d (GuardPair.cancel z)
      rcases w with ⟨v,f⟩|⟨_,f⟩
      · exact .inl ⟨v,GuardPair.cancel f⟩
      exact (m (ProfileTrees.law.trans rawHit f)).elim
    | pair _ t' u' m n =>
      rcases (l.project (pairOne a t' u' _) e).2 with ⟨_,v⟩|⟨_,v⟩
      · exact (MixPair.exclude m n (ProfileTrees.law.trans (left _ _) v)).elim
      exact (no (ProfileTrees.law.trans v (upIn _))).elim
  | @pair W T U b t u _ _ =>
    have l := pairOne a t u W
    have no := noSmall (pairedLarge (k:=k) (C:=C) (V:=V) (T:=T) (U:=U))
    cases h with
    | low _ n => exact ((lowFacts n _ _).1 (l.1.map e)).elim
    | whole =>
      rcases (l.project (wholeOne a.big a.high a.quiet L _) e).2 with ⟨_,v⟩|⟨_,v⟩ <;>
        exact (no v).elim
    | raw _ r' t' m u' =>
      rcases (l.project (rawOne a r' t' u' _) e).2 with ⟨v,_⟩|⟨_,v⟩
      · exact (m v).elim
      exact (m (ProfileTrees.law.trans pairedHit v)).elim
    | pair d t' u' m n =>
      obtain ⟨z,w⟩ := l.project (pairOne a t' u' _) e
      apply b.wrap d (GuardPair.cancel z)
      rcases w with ⟨_,v⟩|⟨_,v⟩
      · exact MixPair.reflect m n v
      exact (no (ProfileTrees.law.trans v (upIn _))).elim

#print axioms Image.reflect
end TreeThree.JointQuiet
end
