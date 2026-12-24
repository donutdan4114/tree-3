import TreeThree.WeakIndexed
import TreeThree.MustPlay

/-! Locate the transition between quadruples and triples at an explicit
turn in every longest play of uppercase TREE(3). -/
namespace TreeThree.WeakBlock
open TreeResearch GlobalExchange
open NativeBranches (real)
open FundingShapes (Bi leaf C)
open Small (E)
open QuadPhase (Free rack triples)
open MarkedNext (SameTree Double)
open Eleven (Triple)
open FriedmanOrderBridge (TREE)
open Phase (Best)
open MultiOrder (paint)
variable {w : Bi} {xs : List Small.Bi} {p Y : Small.Bi}

theorem last (s : Shift.Payload w) (opt : Best 12 (Free w) xs) :
    ∃ pre T, xs = pre ++ [T] ∧ pre.length = 844424930131959 ∧
      T.n = 9 ∧ SameTree (rack w (leaf C)) T := by
  have fit : (real (rack w (leaf C))).n = 9 := QuadPhase.rackSize s _
  obtain ⟨T,m,u,v⟩ := MustPlay.initial opt (QuadPhase.rackValid s Eight.green)
    (fit.le.trans (by decide))
  obtain ⟨pre,tail,rfl⟩ := List.append_of_mem m
  have eq : SameTree (rack w (leaf C)) T := ⟨u,v⟩
  have size := eq.size.symm.trans fit
  have clear : tail = [] := by
    cases tail with
    | nil => rfl
    | cons U us =>
      have h := opt.2.1 U (List.mem_append_right _ (.tail _ (.head _)))
      obtain ⟨A,g,e⟩ := Eleven.singleQuad s h.1 h.2
      have le := (NativeBranches.exact ..).mp (QuadPhase.rackMono w (DModel.green g))
      have hit : E T U := ProfileTrees.law.trans v (ProfileTrees.law.trans le e.1)
      exact ((splitLegal opt.1).2.1.2.1 _ (.head _) hit).elim
  subst tail
  have len := opt.2.2.trans (QuadPhase.twelve s)
  rw [WeakExact.value,List.length_append,List.length_singleton] at len
  exact ⟨pre,T,rfl,by omega,size,eq⟩

theorem split (s : Shift.Payload w) (layout : Eleven.layout w xs) :
    ∃ T U quads V W trios rest,
      xs = T :: U :: (quads ++ V :: W :: (trios ++ rest)) ∧
      quads.length = 844424930131959 ∧ Best 12 (Free w) (quads ++ [V]) ∧
      V.n = 9 ∧ SameTree (rack w (leaf C)) V ∧
      W.n = 844424930131972 ∧ Best 844424930131972 (Triple w) (W::trios) ∧
      (W::trios).length = triples 844424930131967 := by
  obtain ⟨T,U,qs,ts,rest,_,rfl,_,_,_,_,b,_,_,_,_,g,n⟩ := layout
  obtain ⟨pre,V,rfl,len,v,same⟩ := last s b
  rw [WeakExact.value] at g n
  have valid : Triple w (real (Eleven.blades w 3)) :=
    QuadPhase.triple w (a:=Greens.gs 3) (fun _ => Eight.green)
  have fit : (real (Eleven.blades w 3)).n = 8 := NineTriple.leafSize s 3
  obtain ⟨_,W,trios,rfl,full⟩ := Phase.block (Eleven.expand s) g valid
    (fit.le.trans (by decide))
  exact ⟨T,U,pre,V,W,trios,rest,by simp [List.append_assoc],len,b,v,same,full,g,n⟩

/-- In all longest plays there are exactly 844424930131970 earlier
moves before the nine-vertex tree and its full-budget successor. -/
theorem sizes {moves : List (Tree 3)} (ok : TreeLegal 1 moves) (opt : moves.length = TREE 3) :
    ∃ pre post : List Nat, pre.length = 844424930131970 ∧
      moves.map Tree.n = pre ++ 9 :: 844424930131972 :: post := by
  obtain ⟨first,d,ys,a,front,tail,final,p,Y,w,rfl,_,_,u,r,_,sz,h,_⟩ := Eleven.optimal ok opt
  obtain ⟨T,U,qs,V,W,ts,rest,rfl,len,_,v,_,z,_⟩ := split r.payload h
  refine ⟨first.n :: (front.map Tree.n ++ T.n :: U.n :: qs.map Tree.n),
    ((ts ++ rest).map Tree.n ++ final.map Tree.n),?_,?_⟩
  · simp only [List.length_append,List.length_map,List.length_cons]
    omega
  rw [List.map_cons]
  have eq : (ys.map (OpeningEquivalence.includeTree d)).map Tree.n =
      (ys.map (paint a 1)).map Tree.n := by rw [List.map_map,List.map_map]; rfl
  have fin : (final.map (MultiOrder.mono (1 : Fin 2))).map Tree.n = final.map Tree.n := by
    rw [List.map_map]
    rfl
  rw [eq,u]
  simp only [List.map_append,List.map_cons,fin,v,z,List.cons_append,List.append_assoc]

theorem jump {moves : List (Tree 3)} (ok : TreeLegal 1 moves) (opt : moves.length = TREE 3) :
    (moves.map Tree.n)[844424930131970]? = some 9 ∧
      (moves.map Tree.n)[844424930131971]? = some 844424930131972 := by
  obtain ⟨pre,post,len,eq⟩ := sizes ok opt
  rw [eq,List.getElem?_append_right len.le,
    List.getElem?_append_right (by omega : pre.length ≤ 844424930131971),len]
  exact ⟨rfl,rfl⟩

theorem forest :
    GreenForests.value 5 = 844424930131962 + triples 844424930131967 := by
  rw [Eleven.forest,WeakExact.value]

noncomputable def wide := 844424930131962 + triples 844424930131967

theorem formula (r : Shift.Order p Y w) :
    TREE 3 = SharedFinish.run (SharedFinish.run (5 + (wide +
      peak (10 + wide) (Double p Y w))) + 7) - 1 := by
  rw [TenOpening.forest r,forest]
  rfl

#print axioms split
#print axioms jump
#print axioms formula
end TreeThree.WeakBlock
