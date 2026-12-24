import TreeThree.LeastFixed
import TreeThree.PairStartSharp

/-! At (L,Y,D) every subsequent middle arm misses D. In the pair
replay only the second case occurs. The constant arm can be lowered
to Y throughout, which protects the entire strict pair supply. -/
noncomputable section
namespace TreeThree.OneCover
open TreeResearch GlobalExchange
open ProfileTrees (E)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (top mid)
open LeastUpper (Fixed Game Above)
open MiddleSingle (Large Single line)
open MiddlePacket (R)
variable {k s r t n i j : Nat} {L C D W T V U T' V' : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}
variable {P : Tree 1 → Prop}

def Change (k : Nat) (x p : Trio) :=
  ∃ Q, mid k Q ∧ x = ![B k,R k (J k),Q] ∧ p = line k Q

theorem change (a : MiddlePacket.Image k (J k) D x i p) : ∃ q, Change k p q := by
  have h := a.shape
  rw [a.padded]
  generalize MiddlePacket.base k (J k) D x = u at h ⊢
  cases h with
  | one _ _ t _ m => exact (m t.1).elim
  | two _ w t v _ _ =>
    exact ⟨_,_,MiddlePacket.slotMid a.big a.c (MiddlePacket.Kmid a.big a.d w t v) i,rfl,rfl⟩

theorem Change.price (hk : 6 ≤ k) (a : Change k x p) : cost p ≤ cost x + 0 := by
  obtain ⟨Q,_,rfl,rfl⟩ := a
  rw [MiddleSingle.lineCost,cost3,bSize,MiddlePacket.Rsize hk,jSize]
  omega

theorem Change.reflect (hk : 6 ≤ k) (a : Change k x p) (b : Change k y q)
    (e : Match p q) : Match x y := by
  obtain ⟨Q,_,rfl,rfl⟩ := a
  obtain ⟨Q',v,rfl,rfl⟩ := b
  exact MixOrder.vec (ProfileTrees.law.refl _) (ProfileTrees.law.refl _)
    (MiddleSingle.lineBack hk v e)

theorem replay (hk : 6 ≤ k) (u : top k L) (d : mid k D)
    (size : cost ![L,J k,D] ≤ s) (play : Play (s+1) xs)
    (all : ∀ x ∈ xs, Above k L x) (avoid : ∀ x ∈ xs, ¬ Match ![L,J k,D] x)
    (fit : (k+1)*(s+1)+4*s ≤ r) :
    ∃ ys, Play r ys ∧ ys.length = (k+1)*xs.length ∧ ∀ p ∈ ys, Single k p := by
  have cap : cost ![B k,J k,D] ≤ s := (TrioNext.mono
    (MixOrder.vec u.1 (ProfileTrees.law.refl _) (ProfileTrees.law.refl _))).trans size
  obtain ⟨ws,leg,len,ok⟩ := MiddleCut.replayImages hk (JointWarm.mid hk) d cap play
    (fun x m => (all x m).product) (fun x m => (all x m).avoid hk (avoid x m)) fit
  have has (x) (m : x ∈ ws) : ∃ p, Change k x p := by
    obtain ⟨y,_,i,a⟩ := ok x m
    exact change a
  obtain ⟨ys,after,l,seen⟩ := Slot.replay (I:=Change k)
    (fun a => Change.price hk a) (fun a b => Change.reflect hk a b) leg has
      (by omega : r+0 ≤ r)
  refine ⟨ys,after,l.trans len,?_⟩
  intro p m
  obtain ⟨x,n,Q,v,_,rfl⟩ := seen p m
  exact MiddleSingle.lineOK hk v

#print axioms change
#print axioms Change.price
#print axioms Change.reflect
#print axioms replay
end TreeThree.OneCover
end
