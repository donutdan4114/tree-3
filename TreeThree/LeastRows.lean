import TreeThree.LeastReplay

/-! Two strictly positive unary extensions of the marker keep the
filler disjoint from both replay packets. Sixty rows of sorted pairs
pay the full charge, including the change to the least upper L. -/
noncomputable section
namespace TreeThree.LeastUpper
open TreeResearch
open ProfileTrees (E)
open QuadPhase (Trio Match Play cost)
open StarWarm (leaves)
open UnaryWarm (cost3)
open MarkedCut (mid top)
open ArmReplay (stem stemSize stemIn)
open MiddlePacket (R Rsize Rmid stemMid)

variable {k s r : Nat} {L C D : Tree 1}

def stems (k : Nat) (L C : Tree 1) (p : Sorted.Pair) : Trio :=
  ![L,stem (R k C) (p.1+1),stem (R k C) (p.2+1)]

theorem stemsPrice (hk : 6 ≤ k) (p) :
    cost (stems k L C p) = L.n+2*C.n+2*k+18+Sorted.weight p := by
  rw [stems,cost3,stemSize,stemSize,Rsize hk,Sorted.weight]
  omega

theorem stemsOrder (hk : 6 ≤ k) (u : top k L) (c : mid k C) {x y : Sorted.Pair}
    (a : Sorted.sorted x) (b : Sorted.sorted y)
    (e : Match (stems k L C x) (stems k L C y)) : Sorted.lePair x y := by
  have h := (MarkedCut.order u (stemMid hk (Rmid hk c) (y.1+1))
    (stemMid hk (Rmid hk c) (y.2+1))).mp e
  exact MiddleCut.fillerOrder hk c a b (MixOrder.either (ProfileTrees.law.refl _) h.2)

theorem stemsPlay (hk : 6 ≤ k) (u : top k L) (c : mid k C) {us : List Sorted.Pair}
    (play : Sorted.Pairs s us) (fit : L.n+2*C.n+2*k+18+s ≤ r) :
    Play r (us.map (stems k L C)) := by
  induction us generalizing s r with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨⟨small,miss,rest⟩,all⟩ := play
    rw [List.map_cons]
    refine ⟨by rw [stemsPrice hk]; omega,?_,
      ih ⟨rest,fun y m => all y (.tail _ m)⟩ (by omega)⟩
    intro p m e
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact miss y l (stemsOrder hk u c (all x (.head _)) (all y (.tail _ l)) e)

theorem payRows (eq : k = leaves-1) (u : top k L) (lb : L.n ≤ k+6)
    (large : 8*(k+3) ≤ s) (len : r+L.n+2*(k+3) = s)
    (size : cost ![L,C,D] ≤ s) (le : C.n ≤ D.n) (c : mid k C) :
    ∃ ws, Play (s+r) ws ∧ (k+1)*(s+1)+4*s+3 ≤ ws.length ∧
      ∀ p ∈ ws, ∃ T V, p = ![L,T,V] ∧ mid k T ∧ mid k V ∧
        E (R k C) T ∧ E (R k C) V ∧ (R k C).n < T.n ∧ (R k C).n < V.n := by
  have big : 500 ≤ k := by subst k; decide
  have hk : 6 ≤ k := by omega
  let l := s-5*k-30
  have lo : s ≤ 4*(l-115) := by unfold l; omega
  have lim : 120 ≤ l+2 := by omega
  obtain ⟨us,⟨play,_⟩,n⟩ := Sorted.rowsLower 60 l lim
  have fit : L.n+2*C.n+2*k+18+l ≤ s+r := by
    rw [cost3] at size
    unfold l
    omega
  refine ⟨_,stemsPlay hk u c play fit,?_,?_⟩
  · rw [List.length_map]
    unfold Sorted.P at n
    have fee := MiddleCut.fee eq (by omega : 1 ≤ s)
    have upper : l ≤ s := by unfold l; omega
    omega
  intro p m
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
  exact ⟨_,_,rfl,stemMid hk (Rmid hk c) _,stemMid hk (Rmid hk c) _,
    stemIn _ _,stemIn _ _,by rw [stemSize]; omega,by rw [stemSize]; omega⟩


#print axioms stemsPrice
#print axioms stemsOrder
#print axioms stemsPlay
#print axioms payRows
end TreeThree.LeastUpper
end
