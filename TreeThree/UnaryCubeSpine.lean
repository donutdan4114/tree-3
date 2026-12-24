import TreeThree.UnaryCubeTypes

/-! A tree missing the unary extension has only small children.
Put them along a binary spine ending in the smaller star. All three
tests need arity greater than two and strictly exceed the terminal. -/
noncomputable section
namespace TreeThree.UnaryCube
open TreeResearch
open ProfileTrees (E)
open RayShape (node project align child bush up chain bushSize total)
open StarWarm (graft high more leaves)
open FullCode (spine spineSize spineIn spineOrder)
open GuardPair (fork forkSize)
open ArmReplay (stem stemIn stemCancel)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open StarSpare (High)
open StarTypes (Two low pad)
variable {k m n i j : Nat} {T U V W T' U' V' W' : Tree 1} {x y p q : Trio}

local notation "A" => (bush (k+1))
local notation "B" => (bush (k+2))
local notation "X" => (up A)
local notation "Y" => (StarForms.Elong (k+1))
local notation "D" => (graft 2 A)

inductive Spine (k : Nat) : Tree 1 → Tree 1 → Prop where
  | build {m T} {f : Fin m → Tree 1} (l : E T (node f)) (r : E (node f) T)
      (small : ∀ i, ¬ E (bush (k+1)) (f i)) : Spine k T (spine (bush (k+1)) f)

theorem encode (ban : ¬ E X T) : ∃ W, Spine k T W := by
  obtain ⟨m,f,l,r,_⟩ := RayShape.split T
  refine ⟨_,.build l r ?_⟩
  intro i e
  exact ban (ProfileTrees.law.trans (align (fun _ => i)
    (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => e)) r)

theorem Spine.reflect (a : Spine k T W) (b : Spine k T' W') (e : E W W') : E T T' := by
  cases a with
  | build l _ _ =>
    cases b with
    | build _ r small =>
      exact ProfileTrees.law.trans l (ProfileTrees.law.trans (spineOrder small e) r)

theorem Spine.large (a : Spine k T W) : E A W := by
  cases a
  exact spineIn _ _

private theorem miss {g : Fin m → Tree 1} {f : Fin n → Tree 1} (big : 2 < n)
    (h : E A (node f)) (ban : ¬ E (node f) A) (small : ∀ i, ¬ E A (g i)) :
    ¬ E (node f) (spine A g) := by
  induction m with
  | zero => exact ban
  | succ m ih =>
    intro e
    rw [spine] at e
    rcases project e with ⟨p,i,_⟩|⟨j,r⟩
    · exact (not_le_of_gt big) (NativeChildren.finiteInjection p (fun _ _ => @i _ _))
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) j with rfl|rfl
    · exact small 0 (ProfileTrees.law.trans h r)
    exact ih (g:=fun i => g i.succ) (fun i => small i.succ) r

theorem highY (k : Nat) : E (bush (k+1)) (StarForms.Elong (k+1)) := high k _

theorem Spine.miss (hk : 2 ≤ k) (a : Spine k T W) : ¬ E B W ∧ ¬ E Y W ∧ ¬ E D W := by
  cases a with
  | build _ _ small =>
    have d : E A D := child (StarWarm.arms 2 A) 0
    refine ⟨miss (by omega) (more (by omega)) ?_ small,
      miss (by omega) (highY k) ?_ small,miss (by decide) d ?_ small⟩
    · exact StarWarm.noSmall (T:=B) (by rw [bushSize,bushSize]; omega)
    · exact StarWarm.noSmall (T:=Y) (by rw [StarForms.elongatedSize (by omega)]; omega)
    exact StarWarm.noSmall (T:=D) (by rw [StarWarm.price]; omega)

private theorem size (g : Fin m → Tree 1) :
    (spine A g).n ≤ (k+2)*(node g).n := by
  rw [spineSize,bushSize,total,Nat.mul_add,Nat.mul_one,Finset.mul_sum]
  apply Nat.add_le_add (by omega)
  apply Finset.sum_le_sum
  intro i _
  have l := (g i).nonempty
  exact (by omega : (g i).n+1 ≤ 2*(g i).n).trans (Nat.mul_le_mul_right _ (by omega))

theorem Spine.size (a : Spine k T W) : W.n ≤ (k+2)*T.n := by
  cases a with
  | @build m T f _ r _ => exact (size f).trans (Nat.mul_le_mul_left _ (ProfileTrees.mono r))

#print axioms encode
#print axioms Spine.reflect
#print axioms Spine.miss
#print axioms Spine.size
end TreeThree.UnaryCube
end
