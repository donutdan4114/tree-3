import TreeThree.MixedList
import TreeThree.SevenTarget
import TreeThree.SevenWarm

/-! All four candidates with a nonstar upper extension occur late. -/
noncomputable section
namespace TreeThree.SevenList
open TreeResearch
open RayShape (bush up)
open StarWarm (leaves)
open StarForms (Elong)
open QuadPhase (Trio Match cost)
open PrefixReplay (Delayed)
open TrioMore (Three)
open TrioNext (Opt)
open MixOrder (Both)
variable {x y : Trio} {xs : List Trio} {C : Tree 1}

local notation "A" => (bush leaves)
local notation "B" => (bush (leaves+1))

theorem both (choice : C = up A ∨ C = Elong leaves) :
    Delayed ![A,C,up B] ∧ Delayed ![A,C,Elong (leaves+1)] := by
  have fit : ProfileTrees.E C (FullCode.full leaves 2) := by
    rcases choice with h|h
    · exact (MixedCases.fit (M:=C) (N:=Elong leaves) (.inl ⟨h,rfl⟩)).1
    exact (MixedCases.fit (M:=C) (N:=up A) (.inr ⟨h,rfl⟩)).1
  constructor
  · obtain ⟨c,kit⟩ := SevenKit.spine (by decide : 2 ≤ leaves-1)
    exact (SevenTarget.code kit fit).early (SevenWarm.spine choice)
  obtain ⟨c,kit⟩ := SevenKit.path (by decide : 2 ≤ leaves-1)
  exact (SevenTarget.code kit fit).early (SevenWarm.path choice)

theorem delay (i j : Fin 2) :
    Delayed (MixedList.row (.inr (i,j.succ))) := by
  have h : StarList.arm leaves i.succ = up A ∨ StarList.arm leaves i.succ = Elong leaves := by
    rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) j with rfl|rfl
  · exact (both h).1
  exact (both h).2

theorem forced (i j : Fin 2) (opt : Opt Trio.initial Three xs) (ok : Three x)
    (into : Match x (MixedList.row (.inr (i,j.succ)))) :
    Profile.Present Match (xs.drop (StarDelay.cut Trio.initial)) x := by
  apply (delay i j).forced opt _ ok into
  rw [MixedList.rowCost]
  have := (StarDelay.room (by decide : 4 ≤ Trio.initial) le_rfl).1
  omega

abbrev Index := Fin 5 ⊕ Fin 2

def row (r : Index) : Trio := MixedList.row (Sum.map id (fun i => (i,0)) r)

theorem seven : Fintype.card Index = 7 := by simp [Index]

theorem rowCost (r : Index) : cost (row r) = Trio.initial+1 := MixedList.rowCost _

theorem second (opt : Opt Trio.initial Three (y::x::xs)) : ∃ r, Both x (row r) := by
  obtain ⟨i,h⟩ := MixedList.second opt
  rcases i with i|⟨i,j⟩
  · exact ⟨.inl i,h⟩
  cases j using Fin.cases with
  | zero => exact ⟨.inr i,h⟩
  | succ j => exact ((delay i j).second opt h.1).elim

#print axioms both
#print axioms delay
#print axioms forced
#print axioms seven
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

theorem transferList {Index : Type} (row : Index → Trio)
    (rowCost : ∀ r, cost (row r) = Trio.initial+1)
    (pick : ∀ {x y : Trio} {xs : List Trio}, Opt Trio.initial Three (y::x::xs) →
      ∃ r, MixOrder.Both x (row r)) {moves : List (Tree 3)} (legal : TreeLegal 1 moves)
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
    obtain ⟨r,both⟩ := pick o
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

theorem uppercase {moves : List (Tree 3)} (legal : TreeLegal 1 moves)
    (opt : moves.length = TREE 3) :
    ∃ (d : Fin 3) (a : Fin 2) (w : Bi) (T U : Tree 3) (r : Index), Payload w ∧
      moves[844424930131971]? = some T ∧ Same (image d a w candidate) T ∧
      moves[844424930131972]? = some U ∧ U.n = 844424930131973 ∧
      Same (image d a w (row r)) U :=
  transferList row rowCost second legal opt

#print axioms transferList
#print axioms uppercase
end TreeThree.SevenList
end
