import TreeThree.ExtraSplit

/-! An upper arm is kept under a guarded fork. The other two arms
either have a spine and a double marker, or a split and a packed pair. -/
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

inductive Pair (k : Nat) (c : Tree 1 → Tree 1) : Tree 1 → Tree 1 → Tree 1 → Tree 1 → Prop
  | unary {T V L} : Spine k T L → ¬ E (B k) V →
      Pair k c T V L (fork (double (full (k+1) 6)) V)
  | rank {T V} : ¬ E (full (k+1) 3) T → ¬ E (full (k+1) 3) V →
      Pair k c T V (double (A k)) (pack (full (k+1) 6) (c T) (c V))

theorem Pair.first (hk : 6 ≤ k) (a : Pair k c T V L U) :
    E (A k) L ∧ ¬ E (B k) L ∧ ¬ E (J k) L ∧ ¬ E (D k) L := by
  cases a with
  | unary w _ => exact ⟨w.large,w.miss (by omega)⟩
  | rank => exact ⟨left _ _,splitQuiet hk⟩

theorem Pair.second (hk : 6 ≤ k) (kit : Kit (k+1) 2 c) (a : Pair k c T V L U) :
    E R U ∧ ¬ E (B k) U := by
  cases a with
  | unary w v =>
    exact ⟨ProfileTrees.law.trans (left _ _) (left _ _),
      noFork hk (noFork hk (fullDegree _ _) (fullDegree _ _)) v⟩
  | rank t v =>
    refine ⟨child ![R,c T,c V] 0,upperMiss (by omega) ?_⟩
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact fullDegree _ _
    · exact (kit.code _ t).2.1
    exact (kit.code _ v).2.1

theorem Pair.ban (hk : 6 ≤ k) (a : Pair k c T V L U) : ¬ E R L := by
  cases a with
  | unary w _ => exact fun e => splitMiss w (ProfileTrees.law.trans (splitIn hk) e)
  | rank =>
    intro g
    rcases project g with ⟨p,i,_⟩|⟨i,q⟩
    · have := NativeChildren.finiteInjection p (fun _ _ => @i _ _)
      omega
    have l : (A k).n < (R).n :=
      (FullCode.fullStrict (by omega : 0 < k+1) 1).trans_le
        (ProfileTrees.mono (fullIn (by omega : 0 < k+1) (by decide : 2 ≤ 6)))
    rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl <;>
      exact (not_le_of_gt l) (ProfileTrees.mono q)

theorem Pair.back (kit : Kit (k+1) 2 c) (a : Pair k c T V L U)
    (b : Pair k c T' V' L' U') (l : E L L') (u : E U U') :
    E T T' ∧ E V V' ∨ E T V' ∧ E V T' := by
  cases a with
  | unary w _ =>
    cases b with
    | unary w' _ => exact .inl ⟨w.reflect w' l,GuardPair.cancel u⟩
    | rank t v =>
      exact (MixPair.exclude (kit.code _ t).1 (kit.code _ v).1
        (ProfileTrees.law.trans (left _ _) u)).elim
  | rank t v =>
    cases b with
    | unary w' _ => exact (splitMiss w' l).elim
    | rank t' v' =>
      rcases MixPair.reflect (kit.code _ t').1 (kit.code _ v').1 u with ⟨m,n⟩|⟨m,n⟩
      · exact .inl ⟨kit.back _ _ t t' m,kit.back _ _ v v' n⟩
      exact .inr ⟨kit.back _ _ t v' m,kit.back _ _ v t' n⟩

#print axioms Pair.first
#print axioms Pair.second
#print axioms Pair.ban
#print axioms Pair.back
end TreeThree.Extra
end
