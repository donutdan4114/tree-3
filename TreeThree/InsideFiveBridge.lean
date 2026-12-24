import TreeThree.InsideFive

noncomputable section
namespace TreeThree.InsideDepth
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open MiddleSingle (Large)
open StrictSeeds (spike form)
open CombLevels (Word tree)
variable {n d : Nat} {T V W U X Y : Tree 1} {x y : Trio}

open FundingShapes
open FriedmanOrderBridge (TREE)
open StarBridge (Same image imageOrder)
open Shift (Payload)
open Profile (Present)
open MarkedCut (mid)
variable {a : Fin 2} {c : Fin 3} {w : Bi}
  {xs : List Trio} {ys : List (Tree 3)}

private theorem lookup (rel : List.Forall₂ (fun x U => Same (image c a w x) U) xs ys)
    (m : x ∈ xs) : ∃ U ∈ ys, Same (image c a w x) U := by
  induction rel with
  | nil => contradiction
  | @cons z u l r h _ ih =>
    rcases List.mem_cons.mp m with rfl|i
    · exact ⟨u,.head _,h⟩
    obtain ⟨V,j,q⟩ := ih i
    exact ⟨V,.tail _ j,q⟩

def complete (n : Nat) (c : Fin 3) (a : Fin 2) (w : Bi)
    (b : Bool) (moves : List (Tree 3)) : Prop :=
  ∀ W ∈ uppers (n+1) b, ∀ T, mid (n+1) T → T.n ≤ cap n →
    Present E moves (image c a w ![W,J (n+1),T])

theorem uppercase {moves : List (Tree 3)} (legal : TreeLegal 1 moves)
    (opt : moves.length = TREE 3) :
    ∃ (c : Fin 3) (a : Fin 2) (w : Bi) (b : Bool),
      Payload w ∧ complete (leaves-2) c a w b moves := by
  obtain ⟨x,xs,play,ok,len,c,a,w,p,pre,T,ts,post,e,size,links,pos,h⟩ :=
    StarBridge.block legal opt
  have o := TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len
  have ht : 42 ≤ Trio.initial := by decide
  have reach := BinaryDelay.reach ht
  have long := BinaryDelay.length ht o
  cases xs with
  | nil => rw [List.length_cons,List.length_nil] at long; omega
  | cons y ys =>
    obtain ⟨b,all⟩ := five (n:=leaves-2) rfl o
    refine ⟨c,a,w,b,p,?_⟩
    intro W i U m f
    obtain ⟨v,j,l,r⟩ := all W i U m f
    obtain ⟨Z,k,s,t⟩ := lookup links j
    refine ⟨Z,?_,ProfileTrees.law.trans ((imageOrder c a p).mpr l) s,
      ProfileTrees.law.trans t ((imageOrder c a p).mpr r)⟩
    rw [e]
    exact List.mem_append_right _ (List.mem_append_left _ k)

theorem inAll {moves : List (Tree 3)} {b : Bool} (eq : n+1 = leaves-1)
    (h : complete n c a w b moves) {i : Nat} (le : i ≤ 20*Trio.initial)
    (f : Full (n+2) i T) (hw : W ∈ uppers (n+1) b) :
    Present E moves (image c a w ![W,J (n+1),T]) := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  have l := fits (d:=n+2) (t:=Trio.initial) (by omega)
    (by unfold leaves at eq; norm_num; omega) (by decide)
  have a := witnessMono (by omega : 2 ≤ n+2) le
  apply h W hw _ (f.middle hn)
  rw [f.cost,cap]
  omega

#print axioms uppercase
#print axioms inAll
end TreeThree.InsideDepth
end
