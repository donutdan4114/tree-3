import TreeThree.TrioLength

/-! The three compulsory stretches in actual longest three-colour plays.
All sizes are numbers of vertices including the root and fixed pattern. -/
namespace TreeThree.Trio
open TreeResearch GlobalExchange FundingShapes
open T5 (frame arms high)
open EightCover (two)
open MixedOrder (Fits frameEnter frameMatch)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total matchRoot upGreen highGreen highSize)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open Phase (Best)

variable {w A D X Y Z : Bi} {T U V : Small.Bi} {a b : Fin 3 → Bi}
  {t k j n : Nat} {xs : List Small.Bi}

open FriedmanOrderBridge (TREE)
open MultiOrder (paint)
open GoucherRuns (weak)

def BandSizes (ns : List Nat) (t l e : Nat) :=
  ns.length = l ∧ ns.head? = some t ∧ ns.getLast? = some e

noncomputable def firstTwo := thick initial + middle (initial + thick initial)

/-- In the true maximum, the three successive groups end with sizes
11, 10 and 8. Each group opens at full allowance, as does the next game. -/
theorem sizes {moves : List (Tree 3)} (legal : TreeLegal 1 moves)
    (opt : moves.length = TREE 3) :
    ∃ pre one two three post : List Nat,
      moves.map Tree.n = pre ++ one ++ two ++ three ++ post ∧
      pre.length = 844424930131971 ∧ pre.getLast? = some 9 ∧
      BandSizes one 844424930131972 (thick initial) 11 ∧
      BandSizes two (844424930131972+thick initial) (middle (initial+thick initial)) 10 ∧
      BandSizes three (844424930131972+firstTwo) (weak (next initial - 3)) 8 ∧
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
  obtain ⟨xh,xe⟩ := x.ends
  obtain ⟨yh,ye⟩ := y.ends
  obtain ⟨zh,ze⟩ := z.ends
  have ve : (TrioPrune.full w).nodes.length = 11 := TrioPrune.fullSize r.payload
  have ue : (TrioPrune.half w).nodes.length = 10 := TrioPrune.halfSize r.payload
  have we : (root w (last (leaf C))).nodes.length = 8 := lastSize r.payload _
  rw [ve] at xe
  rw [ue] at ye
  rw [we] at ze
  rw [show initial + thick initial + 5 = 844424930131972+thick initial by unfold initial; omega] at yh
  rw [show next initial + 5 = 844424930131972+firstTwo by unfold next firstTwo initial; omega] at zh
  have lastNine (ns : List Nat) : (ns ++ [W.n]).getLast? = some 9 := by simp [szW]
  refine ⟨(first.n :: (front.map Tree.n ++ T.n :: U.n :: qs'.map Tree.n)) ++ [W.n],
    one.map Tree.n,two.map Tree.n,three.map Tree.n,
    V.n :: (rest.map Tree.n ++ cs.map Tree.n ++ ds.map Tree.n ++ final.map Tree.n),?_,?_,
    lastNine (first.n :: (front.map Tree.n ++ T.n :: U.n :: qs'.map Tree.n)),⟨by rwa [List.length_map],xh,xe⟩,⟨by rwa [List.length_map],yh,ye⟩,
    ⟨by rwa [List.length_map],zh,ze⟩,by simp only [List.head?_cons,m]; congr 1; omega⟩
  · have eq : (ys.map (OpeningEquivalence.includeTree d)).map Tree.n =
        (ys.map (paint a 1)).map Tree.n := by rw [List.map_map,List.map_map]; rfl
    rw [List.map_cons,eq,u]
    have fin : (final.map (MultiOrder.mono (1 : Fin 2))).map Tree.n = final.map Tree.n := by
      rw [List.map_map]
      rfl
    simp only [List.map_append,List.map_cons,List.map_nil,fin,List.append_assoc,List.cons_append,
      List.nil_append]
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

#print axioms sizes

end TreeThree.Trio
