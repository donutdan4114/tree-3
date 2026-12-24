import TreeThree.MixedDelay
import TreeThree.StarListFinal

/-! Remove both delayed mixed shapes from the list for turn two. -/
noncomputable section
namespace TreeThree.MixedList
open TreeResearch
open RayShape (bush up)
open QuadPhase (Trio Match cost)
open TrioMore (Three)
open TrioNext (Opt)
open StarWarm (leaves)
open StarForms (Elong)
open MixOrder (Both)
variable {x y : Trio} {xs : List Trio}

abbrev Index := Fin 5 ⊕ (Fin 2 × Fin 3)

def keep : Fin 5 → Fin 7 := ![0,3,4,5,6]

def row (r : Index) : Trio := StarList.row (Sum.map keep id r)

theorem eleven : Fintype.card Index = 11 := by simp [Index]

theorem rowCost (r : Index) : cost (row r) = Trio.initial+1 := StarList.rowCost _

private theorem same : Match (StarList.row (.inl 1))
    ![up (bush leaves),up (bush leaves),Elong leaves] := by
  refine ⟨id,Function.injective_id,?_⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
    exact ProfileTrees.law.refl _

private theorem order : Match (StarList.row (.inl 2))
    ![Elong leaves,Elong leaves,up (bush leaves)] := by
  refine ⟨![2,0,1],by decide,?_⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
    exact ProfileTrees.law.refl _

theorem second (opt : Opt Trio.initial Three (y::x::xs)) :
    ∃ r, Both x (row r) := by
  obtain ⟨i,h⟩ := StarList.second opt
  have t : 1 < Trio.initial := by decide
  have p := t.trans (StarDelay.room (by decide : 4 ≤ Trio.initial) le_rfl).1
  cases i with
  | inr i => exact ⟨.inr i,h⟩
  | inl i =>
    rcases (by decide : ∀ i : Fin 7, i=1 ∨ i=2 ∨ ∃ j, i=keep j) i with rfl|rfl|⟨j,rfl⟩
    · exact (MixedDelay.early (pre:=[y]) (M:=up (bush leaves)) (N:=Elong leaves)
        (.inl ⟨rfl,rfl⟩) opt p (TrioNext.law.trans h.1 same)).elim
    · exact (MixedDelay.early (pre:=[y]) (M:=Elong leaves) (N:=up (bush leaves))
        (.inr ⟨rfl,rfl⟩) opt p (TrioNext.law.trans h.1 order)).elim
    exact ⟨.inl j,h⟩

#print axioms eleven
#print axioms rowCost
#print axioms second

open GlobalExchange FundingShapes
open FriedmanOrderBridge (TREE)
open StarBridge (Same image imageOrder)
open StarChoice (candidate)
open Shift (Payload)
open QuadPhase (Trio Match)
open TrioMore (Three)

private theorem transfer {d : Fin 3} {a : Fin 2} {w : Bi} {x y : Trio} {T : Tree 3}
    (p : Payload w) (both : MixOrder.Both x y) (h : Same (image d a w x) T) :
    Same (image d a w y) T :=
  ⟨ProfileTrees.law.trans ((imageOrder d a p).mpr both.2) h.1,
    ProfileTrees.law.trans h.2 ((imageOrder d a p).mpr both.1)⟩

theorem uppercase {moves : List (Tree 3)} (legal : TreeLegal 1 moves)
    (opt : moves.length = TREE 3) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (T U : Tree 3) (r : Index), Payload w ∧
      moves[844424930131971]? = some T ∧ Same (image d a w candidate) T ∧
      moves[844424930131972]? = some U ∧ U.n = 844424930131973 ∧
      Same (image d a w (row r)) U := by
  obtain ⟨z,xs,play,ok,len,d,a,w,p,pre,T,ts,post,e,size,links,pos,h⟩ :=
    StarBridge.block legal opt
  have o := TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len
  have first := transfer p (StarOpening.first o) h
  cases xs with
  | nil =>
    have ht : 42 ≤ Trio.initial := by decide
    have := BinaryDelay.reach ht
    have := BinaryDelay.length ht o
    rw [List.length_cons,List.length_nil] at this
    omega
  | cons x xs =>
    obtain ⟨r,both⟩ := second o
    cases links with
    | cons _ tail =>
      cases tail with
      | @cons _ U _ rest hu _ =>
        have g := transfer p both hu
        have n : U.n = (image d a w (row r)).n :=
          le_antisymm (ProfileTrees.mono g.2) (ProfileTrees.mono g.1)
        rw [StarBridge.imageSize _ _ p,rowCost] at n
        refine ⟨d,a,w,T,U,r,p,pos,first,?_,n,g⟩
        rw [e,List.getElem?_append_right (by omega),size]
        rfl

#print axioms uppercase
end TreeThree.MixedList
end
