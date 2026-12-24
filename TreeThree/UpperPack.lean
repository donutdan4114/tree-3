import TreeThree.UpperBase
import TreeThree.WordEscape

/-! The upper arm is the unique arm encoded by the path code.
Its image misses the pair marker. Neither uncoded arm accepts M.
A doubled guard therefore separates the two variable children. -/
noncomputable section
namespace TreeThree.UpperPack
open TreeResearch
open ProfileTrees (E)
open RayShape (child bush chain)
open StarWarm (B J fitsA smallNo)
open UnaryWarm (bSize jSize)
open QuadPhase (Trio cost)
open MixOrder (Both)
open MixPair (pack double packSize doubleSize)
open SevenPath (pair pairSize)
open JointPack (Box output Upper)
open StarObstruction (Domain)
open MixedDelay (copies)

variable {k : Nat} {T V W M U T' V' W' : Tree 1}
  {x : Trio}

private theorem noPair (k : Nat) : ¬ E (bush (k+3)) (pair k) := by
  let f : Fin (k+2) → Tree 1 := Fin.cons (chain 1) (StarWarm.arms k (chain 1))
  intro e
  rcases RayShape.project e with ⟨p,inj,_⟩|⟨j,g⟩
  · have le : k+3 ≤ k+2 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  have lt : (f j).n < k+3+1 := by
    cases j using Fin.cases with
    | zero => change (chain 1).n < _; rw [RayShape.chainSize]; omega
    | succ i =>
      cases i using Fin.cases with
      | zero => change (chain 1).n < _; rw [RayShape.chainSize]; omega
      | succ _ => change RayShape.tip.n < _; rw [RayShape.tipSize]; omega
  exact smallNo lt g

private def guard (k : Nat) (M : Tree 1) := pack M (pair (k+1-2)) (J k)

private def encode (G W T V : Tree 1) := pack (double G) W (pack G T V)

private theorem compare {G : Tree 1} (w : ¬ E G W') (t : ¬ E G T') (v : ¬ E G V')
    (e : E (encode G W T V) (encode G W' T' V')) :
    E W W' ∧ ((E T T' ∧ E V V') ∨ (E T V' ∧ E V T')) := by
  have a : ¬ E (double G) W' :=
    fun h => w (ProfileTrees.law.trans (GuardPair.left G G) h)
  rcases MixPair.reflect a (MixPair.exclude t v) e with ⟨l,r⟩|⟨_,r⟩
  · exact ⟨l,MixPair.reflect t v r⟩
  exact (w (ProfileTrees.law.trans (child ![G,T,V] 0) r)).elim

private theorem boxed (hk : 6 ≤ k) (m : ¬ E (B k) M) (w : ¬ E (B k) W)
    (t : ¬ E (B k) T) (v : ¬ E (B k) V) : Box k (encode (guard k M) W T V) := by
  have g : ¬ E (B k) (guard k M) := by
    refine Slot.noLarge hk m ?_ (MixedWarm.kitX hk).bn
    rw [show B k = bush (k+1-2+3) by unfold B; congr 1; omega]
    exact noPair _
  have j : E (J k) (guard k M) := child ![M,pair (k+1-2),J k] 2
  refine ⟨ProfileTrees.law.trans j (ProfileTrees.law.trans (GuardPair.left _ _)
      (child ![double (guard k M),W,pack (guard k M) T V] 0)),
    Slot.noLarge hk (Extra.noFork hk g g) w (Slot.noLarge hk g t v),?_⟩
  rw [encode,packSize,doubleSize]
  have := ProfileTrees.mono j
  omega

set_option exponentiation.threshold 601 in
private theorem price (hk : 6 ≤ k) (small : k ≤ 2^48) (s : M.n ≤ 2^590)
    (a : Both x ![W,T,V]) (w : U.n ≤ (k+1)*W.n) :
    cost (output k (encode (guard k M) U T V)) ≤ copies * cost x + copies := by
  have budget : 2^596 ≤ copies := by
    unfold copies
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have h := w.trans (Nat.mul_le_mul_right W.n (show k+1 ≤ copies by omega))
  have i := Nat.le_mul_of_pos_left T.n (show 0 < copies by omega)
  have j := Nat.le_mul_of_pos_left V.n (show 0 < copies by omega)
  change (J k).n + (encode (guard k M) U T V).n + (B k).n ≤ _
  rw [a.price,Nat.mul_add,Nat.mul_add,jSize,bSize,encode,packSize,doubleSize,
    packSize,guard,packSize,jSize,pairSize]
  omega

private def Image (k : Nat) (M : Tree 1) (c : Tree 1 → Tree 1) (x : Trio) (P : Tree 1) :=
  ∃ W T V, Both x ![W,T,V] ∧ Domain (k+1) W ∧ ¬ E (B k) T ∧ ¬ E (B k) V ∧
    ¬ E M T ∧ ¬ E M V ∧ P = encode (guard k M) (c W) T V

theorem make (hk : 6 ≤ k) (small : k ≤ 2^48) (m : ¬ E (B k) M) (s : M.n ≤ 2^590) :
    ∃ I, Upper k M I := by
  obtain ⟨f,info,back,_⟩ := WordObstruction.escape (by omega : 3 ≤ k+1)
  refine ⟨Image k M f,?_,?_,?_,?_,?_⟩
  · intro x W T V a w u t v i j
    exact ⟨_,W,T,V,a,⟨ProfileTrees.law.trans (fitsA k) w,u⟩,t,v,i,j,rfl⟩
  · rintro x P ⟨W,T,V,_,w,t,v,_,_,rfl⟩
    exact boxed hk m (info _ w).2.2.1 t v
  · rintro x P ⟨W,T,V,a,w,_,_,_,_,rfl⟩
    exact price hk small s a (info _ w).2.1
  · rintro x P L ⟨W,T,V,_,_,_,_,_,_,rfl⟩ e
    exact SecondLift.branchDive (by decide : 2 ≤ 3) e
  rintro x P y U ⟨W,T,V,a,w,_,_,_,_,rfl⟩ ⟨W',T',V',b,w',_,_,t,v,rfl⟩ e
  have miss : ¬ E (guard k M) (f W') := fun h =>
    (info _ w').2.2.2.1 (ProfileTrees.law.trans (child ![M,pair (k+1-2),J k] 1) h)
  have g : E M (guard k M) := child ![M,pair (k+1-2),J k] 0
  obtain ⟨l,r⟩ := compare miss (fun h => t (ProfileTrees.law.trans g h))
    (fun h => v (ProfileTrees.law.trans g h)) e
  exact a.wrap b (back _ _ w w' l) r

#print axioms make
end TreeThree.UpperPack
end
