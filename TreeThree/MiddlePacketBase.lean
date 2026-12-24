import TreeThree.MarkedLength
import TreeThree.WordEscape

/-! Escape the upper arm and separate the literal upper slot from both middle slots. -/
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

def mark (k : Nat) := SevenPath.pair (k+1-2)
def G (k : Nat) (C : Tree 1) := fork C (mark k)
def R (k : Nat) (C : Tree 1) := stem (G k C) 3
def code (k : Nat) : Tree 1 → Tree 1 :=
  if h : 3 ≤ k+1 then Classical.choose (WordObstruction.escape h) else id

private theorem domain (w : top k W) : StarObstruction.Domain (k+1) W :=
  ⟨ProfileTrees.law.trans (StarWarm.fitsA k) w.1,w.2⟩

theorem codePrice (hk : 6 ≤ k) (w : top k W) : (code k W).n ≤ (k+1)*W.n := by
  have h : 3 ≤ k+1 := by omega
  rw [code,dif_pos h]
  exact ((Classical.choose_spec (WordObstruction.escape h)).1 _ (domain w)).2.1

theorem codeB (hk : 6 ≤ k) (w : top k W) : ¬ E (B k) (code k W) := by
  have h : 3 ≤ k+1 := by omega
  rw [code,dif_pos h]
  exact ((Classical.choose_spec (WordObstruction.escape h)).1 _ (domain w)).2.2.1

theorem codeG (hk : 6 ≤ k) (w : top k W) (C : Tree 1) :
    ¬ E (G k C) (code k W) := by
  have h : 3 ≤ k+1 := by omega
  rw [code,dif_pos h]
  exact fun e => ((Classical.choose_spec (WordObstruction.escape h)).1 _ (domain w)).2.2.2.1
    (ProfileTrees.law.trans (right _ _) e)

theorem codeBack (hk : 6 ≤ k) (w : top k W) (w' : top k W')
    (e : E (code k W) (code k W')) : E W W' := by
  have h : 3 ≤ k+1 := by omega
  rw [code,dif_pos h] at e
  exact (Classical.choose_spec (WordObstruction.escape h)).2.1 _ _ (domain w) (domain w') e

private theorem markSmall (d : Nat) : ¬ E (RayShape.bush (d+3)) (SevenPath.pair d) := by
  intro e
  rcases project e with ⟨p,inj,_⟩|⟨j,g⟩
  · have le : d+3 ≤ d+2 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  let f : Fin (d+2) → Tree 1 :=
    Fin.cons (RayShape.chain 1) (StarWarm.arms d (RayShape.chain 1))
  have lt : (f j).n < d+3+1 := by
    cases j using Fin.cases with
    | zero => change (RayShape.chain 1).n < _; rw [RayShape.chainSize]; omega
    | succ i =>
      cases i using Fin.cases with
      | zero => change (RayShape.chain 1).n < _; rw [RayShape.chainSize]; omega
      | succ _ => change RayShape.tip.n < _; rw [RayShape.tipSize]; omega
  exact StarWarm.smallNo lt g

theorem Gsize (hk : 6 ≤ k) (C) : (G k C).n = C.n+k+5 := by
  rw [G,forkSize,mark,SevenPath.pairSize]
  omega

theorem Rsize (hk : 6 ≤ k) (C) : (R k C).n = C.n+k+8 := by
  rw [R,stemSize,Gsize hk]

theorem Btop (hk : 6 ≤ k) : top k (B k) := by
  refine ⟨ProfileTrees.law.refl _,fun h => (MixedWarm.kitX hk).bn ?_⟩
  exact TrioNext.reverse h (by rw [jSize,bSize])

theorem Gmid (hk : 6 ≤ k) (c : mid k C) : mid k (G k C) := by
  refine ⟨ProfileTrees.law.trans c.1 (left _ _),Extra.noFork hk c.2 ?_⟩
  rw [show B k = RayShape.bush (k+1-2+3) by unfold B; congr 1; omega]
  exact markSmall _

theorem stemMid (hk : 6 ≤ k) (t : mid k T) (i) : mid k (stem T i) :=
  ⟨ProfileTrees.law.trans t.1 (stemIn _ _),JointPack.avoidStem hk t.2 _⟩

theorem Rmid (hk : 6 ≤ k) (c : mid k C) : mid k (R k C) :=
  stemMid hk (Gmid hk c) 3

theorem forkMid (hk : 6 ≤ k) (t : mid k T) (v : ¬ E (B k) V) :
    mid k (fork T V) :=
  ⟨ProfileTrees.law.trans t.1 (left _ _),Extra.noFork hk t.2 v⟩

theorem packMid (hk : 6 ≤ k) (t : mid k T) (v : ¬ E (B k) V) (w : ¬ E (B k) W) :
    mid k (pack T V W) :=
  ⟨ProfileTrees.law.trans t.1 (child ![T,V,W] 0),Slot.noLarge hk t.2 v w⟩

def H (k : Nat) (C W T : Tree 1) :=
  pack (G k C) (code k W) (fork (G k C) T)

def K (k : Nat) (D W T V : Tree 1) :=
  pack (G k D) (code k W) (pack (G k D) T V)

theorem Hmid (hk : 6 ≤ k) (c : mid k C) (w : top k W) (t : mid k T) :
    mid k (H k C W T) := packMid hk (Gmid hk c) (codeB hk w)
  (Extra.noFork hk (Gmid hk c).2 t.2)

theorem Kmid (hk : 6 ≤ k) (d : mid k D) (w : top k W) (t : mid k T) (v : mid k V) :
    mid k (K k D W T V) := packMid hk (Gmid hk d) (codeB hk w)
  (Slot.noLarge hk (Gmid hk d).2 t.2 v.2)

theorem slotMid (hk : 6 ≤ k) (c : mid k C) (v : mid k V) (j) :
    mid k (stem (fork (R k C) V) j) :=
  stemMid hk (forkMid hk (Rmid hk c) v.2) j

theorem Hbig (k C W T) : (R k C).n < (H k C W T).n := by
  rw [H,packSize,forkSize,R,stemSize]
  have := (G k C).nonempty
  have := T.nonempty
  have := (code k W).nonempty
  omega

theorem slotBig (Z V j) : Z.n < (stem (fork Z V) j).n := by
  rw [stemSize,forkSize]
  omega

theorem inSlot (Z V j) : E Z (stem (fork Z V) j) :=
  ProfileTrees.law.trans (left _ _) (stemIn _ _)

#print axioms codePrice
#print axioms codeB
#print axioms codeG
#print axioms codeBack
#print axioms Gsize
#print axioms Rsize
#print axioms Btop
#print axioms Gmid
#print axioms stemMid
#print axioms Rmid
#print axioms forkMid
#print axioms packMid
#print axioms Hmid
#print axioms Kmid
#print axioms slotMid
#print axioms Hbig
#print axioms slotBig
#print axioms inSlot
end TreeThree.MiddlePacket
end
