import TreeThree.TrioMoreEnd

/-! Six mandatory blocks of a longest three-colour play. All sizes
count every vertex, including the fixed frame. -/
namespace TreeThree.TrioMore
open TreeResearch GlobalExchange FundingShapes EJ
open T5 (frame arms high)
open EightCover (two)
open MixedOrder (Fits frameEnter)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total matchRoot upGreen highGreen highSize)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open Phase (Best)
open Trio

variable {w A D X Y Z : Bi} {T U V : Small.Bi} {a b : Fin 3 → Bi}
  {t k j n : Nat} {xs : List Small.Bi}


open FriedmanOrderBridge (TREE)
open MultiOrder (paint)
open GoucherRuns (weak)

noncomputable def secondStart := initial + thick initial

/-- The six terminal sizes in chronological order are 14, 13, 11, 12, 10 and 8.
Each of these six stretches and the succeeding one starts at full allowance.
The lengths involve only two residual maxima (pair and triple) and weak,
using thickLength and middleLength to evaluate the intervening budgets. -/
theorem sizes {moves : List (Tree 3)} (legal : TreeLegal 1 moves)
    (opt : moves.length = TREE 3) :
    ∃ pre a b c d e f post : List Nat,
      moves.map Tree.n = pre ++ a ++ b ++ c ++ d ++ e ++ f ++ post ∧
      pre.length = 844424930131971 ∧ pre.getLast? = some 9 ∧
      BandSizes a 844424930131972 (triple initial) 14 ∧
      BandSizes b (844424930131972+triple initial) (pair (afterTriple initial)) 13 ∧
      BandSizes c (844424930131972+triple initial+pair (afterTriple initial))
        (rowLength (afterTriple initial)) 11 ∧
      BandSizes d (844424930131972+thick initial) (pair secondStart) 12 ∧
      BandSizes e (844424930131972+thick initial+pair secondStart) (rowLength secondStart) 10 ∧
      BandSizes f (844424930131972+firstTwo) (weak (next initial - 3)) 8 ∧
      post.head? = some (844424930131972+duration) := by
  obtain ⟨first,d,ys,a,front,tail,final,p,Y,w,rfl,_,_,u,r,_,sz,_,parts,_⟩ :=
    Eleven.optimal legal opt
  obtain ⟨as,bs,cs,ds,rfl,⟨best,_⟩,⟨_,V,rest,rfl,m⟩,_⟩ := parts
  rw [GreenForests.tenth r,forest,wide] at m
  obtain ⟨T,U,qs,ts,rfl,_,_,q,h⟩ := Eleven.sequence r best
  obtain ⟨qs',W,rfl,num,szW,_⟩ := WeakBlock.last r.payload q
  rw [WeakExact.value] at h
  obtain ⟨one,two,three,rfl,x,l,y,k,z,n⟩ :=
    stages (t:=initial) r.payload (by decide) h
  obtain ⟨A,B,D,u1,b1,b2,b3⟩ := thickSizes (t:=initial) r.payload (by decide) x.1
  obtain ⟨G,H,u2,b4,b5⟩ :=
    middleSizes (t:=secondStart) r.payload (by unfold secondStart initial; omega) y.1
  have m0 : secondStart + 5 = 844424930131972 + thick initial := by
    unfold secondStart initial
    omega
  rw [m0] at b4 b5
  obtain ⟨zh,ze⟩ := z.ends
  have we : (root w (last (leaf C))).nodes.length = 8 := lastSize r.payload _
  rw [we] at ze
  rw [show next initial + 5 = 844424930131972+firstTwo by unfold next firstTwo initial; omega] at zh
  have lastNine (ns : List Nat) : (ns ++ [W.n]).getLast? = some 9 := by simp [szW]
  refine ⟨(first.n :: (front.map Tree.n ++ T.n :: U.n :: qs'.map Tree.n)) ++ [W.n],
    A,B,D,G,H,three.map Tree.n,
    V.n :: (rest.map Tree.n ++ cs.map Tree.n ++ ds.map Tree.n ++ final.map Tree.n),?_,?_,
    lastNine (first.n :: (front.map Tree.n ++ T.n :: U.n :: qs'.map Tree.n)),b1,b2,b3,b4,b5,
    ⟨by rwa [List.length_map],zh,ze⟩,by simp only [List.head?_cons,m]; congr 1; omega⟩
  · have eq : (ys.map (OpeningEquivalence.includeTree d)).map Tree.n =
        (ys.map (paint a 1)).map Tree.n := by rw [List.map_map,List.map_map]; rfl
    rw [List.map_cons,eq,u]
    have fin : (final.map (MultiOrder.mono (1 : Fin 2))).map Tree.n = final.map Tree.n := by
      rw [List.map_map]
      rfl
    simp only [List.map_append,List.map_cons,List.map_nil,fin,u1,u2,List.append_assoc,List.cons_append,
      List.nil_append]
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

#print axioms sizes

end TreeThree.TrioMore
