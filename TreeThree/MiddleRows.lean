import TreeThree.MiddleReplay
import TreeThree.SortedPairs

/-! Using two unary stems on the same marker, a play of sorted
pairs lives entirely in the fixed-upper part of the product. -/
noncomputable section
namespace TreeThree.MiddleCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush bushSize up upIn upSize)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (Product top mid Later)
variable {k s r : Nat} {C D W T V : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}
open ArmReplay (stem stemSize stemIn)
open MiddlePacket (R Rsize Rmid stemMid)

def fill (k : Nat) (C : Tree 1) (p : Sorted.Pair) : Trio :=
  ![B k,stem (R k C) (p.1+1),stem (R k C) (p.2+1)]

theorem fillerPairs (hk : 6 ≤ k) (c : mid k C) (p) :
    Pairs k (fill k C p) :=
  literal hk ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩
    (stemMid hk (Rmid hk c) _) (stemMid hk (Rmid hk c) _)

theorem fillerPrice (hk : 6 ≤ k) (p) :
    cost (fill k C p) = 2*C.n+3*k+21+Sorted.weight p := by
  rw [fill,cost3,bSize,stemSize,stemSize,Rsize hk,Sorted.weight]
  omega

theorem fillerOrder (hk : 6 ≤ k) (c : mid k C) {u v : Sorted.Pair}
    (a : Sorted.sorted u) (b : Sorted.sorted v)
    (e : Match (fill k C u) (fill k C v)) : Sorted.lePair u v := by
  have h := (MarkedCut.order (bTop hk)
    (stemMid hk (Rmid hk c) (v.1+1)) (stemMid hk (Rmid hk c) (v.2+1))).mp e
  unfold Sorted.sorted at a b
  unfold Sorted.lePair
  rcases h.2 with ⟨f,g⟩|⟨f,g⟩ <;>
    have i := ProfileTrees.mono f <;> have j := ProfileTrees.mono g <;>
    rw [stemSize,stemSize] at i j <;> omega

theorem fillerPlay (hk : 6 ≤ k) (c : mid k C) {us : List Sorted.Pair}
    (play : Sorted.Pairs s us) (fit : 2*C.n+3*k+21+s ≤ r) :
    Play r (us.map (fill k C)) := by
  induction us generalizing s r with
  | nil => trivial
  | cons u us ih =>
    obtain ⟨⟨small,miss,rest⟩,all⟩ := play
    rw [List.map_cons]
    refine ⟨by rw [fillerPrice hk]; omega,?_,
      ih ⟨rest,fun v m => all v (.tail _ m)⟩ (by omega)⟩
    intro y m e
    obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
    exact miss v n (fillerOrder hk c (all u (.head _)) (all v (.tail _ n)) e)

#print axioms fillerPairs
#print axioms fillerPrice
#print axioms fillerOrder
#print axioms fillerPlay
end TreeThree.MiddleCut
end
