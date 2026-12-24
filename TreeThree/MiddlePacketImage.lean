import TreeThree.MiddlePacketOrder

/-! Select one unpadded output per source. This makes strict decrease of
the copy index sufficient even when more than one orientation is legal. -/
noncomputable section
namespace TreeThree.MiddlePacket
open TreeResearch
open ProfileTrees (E)
open RayShape (node project child up upIn upSize)
open StarWarm (B J noSmall)
open UnaryWarm (bSize jSize cost3)
open GuardPair (fork left right forkSize)
open MixPair (pack packSize double)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open ArmReplay (stem stemSize stemIn stemCancel)
open MarkedCut (top mid Product)
open StarTypes (pad)
variable {k s i j : Nat} {C D W T V W' T' V' P Q Z Z' : Tree 1}
  {x y p q : Trio}

inductive Raw (k : Nat) (C D : Tree 1) (x : Trio) : Trio → Prop where
  | one {W T V} : Both x ![W,T,V] → top k W → mid k T → mid k V → ¬ E C T →
      Raw k C D x ![B k,H k C W T,fork (R k C) V]
  | two {W T V} : Both x ![W,T,V] → top k W → mid k T → mid k V → ¬ E D T → ¬ E D V →
      Raw k C D x ![B k,R k C,fork (R k C) (K k D W T V)]

theorem raw (a : Product k x) (miss : ¬ Match ![B k,C,D] x) :
    ∃ p, Raw k C D x p := by
  obtain ⟨W,T,V,g,w,t,v⟩ := a
  by_cases l : E C T
  swap
  · exact ⟨_,.one g w t v l⟩
  by_cases r : E C V
  swap
  · have sw (T V : Tree 1) : Match ![W,T,V] ![W,V,T] :=
      MixOrder.either (ProfileTrees.law.refl _) (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩)
    have b : Both x ![W,V,T] :=
      ⟨TrioNext.law.trans g.1 (sw T V),TrioNext.law.trans (sw V T) g.2⟩
    exact ⟨_,.one b w v t r⟩
  exact ⟨_,.two g w t v (fun h => miss (TrioNext.law.trans
    (MixOrder.either w.1 (.inr ⟨r,h⟩)) g.2))
    (fun h => miss (TrioNext.law.trans (MixOrder.vec w.1 l h) g.2))⟩

open Classical in
def base (k : Nat) (C D : Tree 1) (x : Trio) : Trio :=
  if h : ∃ p, Raw k C D x p then Classical.choose h else x

structure Image (k : Nat) (C D : Tree 1) (x : Trio) (i : Nat) (p : Trio) : Prop where
  big : 6 ≤ k
  c : mid k C
  d : mid k D
  shape : Raw k C D x (base k C D x)
  padded : p = pad (base k C D x) i

theorem Image.make (hk : 6 ≤ k) (c : mid k C) (d : mid k D) (a : Product k x)
    (miss : ¬ Match ![B k,C,D] x) (j : Nat) :
    Image k C D x j (pad (base k C D x) j) := by
  refine ⟨hk,c,d,?_,rfl⟩
  rw [base,dif_pos (raw a miss)]
  exact Classical.choose_spec (raw a miss)

theorem Image.choose (hk : 6 ≤ k) (c : mid k C) (d : mid k D) (a : Product k x)
    (miss : ¬ Match ![B k,C,D] x) : ∃ p, ∀ j, Image k C D x j (pad p j) :=
  ⟨_,Image.make hk c d a miss⟩

theorem Image.step (h : Image k C D x i p) (h' : Image k C D x j q) (lt : j < i) :
    ¬ Match p q := by
  intro e
  have a := TrioNext.mono e
  rw [h.padded,h'.padded,StarTypes.price,StarTypes.price] at a
  omega

theorem Raw.arms (h : Raw k C D x p) (hk : 6 ≤ k) (c : mid k C) (d : mid k D) (i : Nat) :
    p 0 = B k ∧ mid k (p 1) ∧ mid k (stem (p 2) i) := by
  cases h with
  | one _ w t v _ => exact ⟨rfl,Hmid hk c w t,slotMid hk c v i⟩
  | two _ w t v _ _ => exact ⟨rfl,Rmid hk c,slotMid hk c (Kmid hk d w t v) i⟩

theorem Image.literal (h : Image k C D x i p) : p 0 = B k := by
  rw [h.padded]
  exact (h.shape.arms h.big h.c h.d i).1

theorem Image.product (h : Image k C D x i p) : Product k p := by
  rw [h.padded]
  obtain ⟨a,t,v⟩ := h.shape.arms h.big h.c h.d i
  exact ⟨_,_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,a.symm ▸ Btop h.big,t,v⟩

theorem Raw.price (h : Raw k C D x p) (hk : 6 ≤ k) (c : mid k C) (d : mid k D)
    (size : cost ![B k,C,D] ≤ s) (small : i < k+1) :
    cost p+i ≤ (k+1)*cost x+4*s := by
  rw [cost3,bSize] at size
  have l := ProfileTrees.mono c.1
  have r := ProfileTrees.mono d.1
  rw [jSize] at l r
  cases h with
  | @one W T V g w _ _ _ =>
    have a := codePrice hk w
    have b := Nat.le_mul_of_pos_left T.n (show 0 < k+1 by omega)
    have f := Nat.le_mul_of_pos_left V.n (show 0 < k+1 by omega)
    rw [cost3,bSize,H,packSize,forkSize,forkSize,Rsize hk,Gsize hk,
      g.price,Nat.mul_add,Nat.mul_add]
    omega
  | @two W T V g w _ _ _ _ =>
    have a := codePrice hk w
    have b := Nat.le_mul_of_pos_left T.n (show 0 < k+1 by omega)
    have f := Nat.le_mul_of_pos_left V.n (show 0 < k+1 by omega)
    rw [cost3,bSize,forkSize,Rsize hk,K,packSize,packSize,Gsize hk,
      g.price,Nat.mul_add,Nat.mul_add]
    omega

theorem Image.price (h : Image k C D x i p) (size : cost ![B k,C,D] ≤ s) (small : i < k+1) :
    cost p ≤ (k+1)*cost x+4*s := by
  rw [h.padded,StarTypes.price]
  exact h.shape.price h.big h.c h.d size small

#print axioms raw
#print axioms Image.make
#print axioms Image.choose
#print axioms Image.step
#print axioms Raw.arms
#print axioms Image.literal
#print axioms Image.product
#print axioms Raw.price
#print axioms Image.price
end TreeThree.MiddlePacket
end
