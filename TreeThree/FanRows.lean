import TreeThree.FanProject

/-! The five consecutive rows of the unrestricted Three optimum,
with their actual allowance shifts and their original positions. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch
open QuadPhase (Trio)
open StarWarm (B leaves)
open RayShape (up)
open TrioNext (Opt)
open SingleSide (label)
open UpperSteps (branch)
variable {n : Nat} {x y : Trio} {xs : List Trio}

def Layout (n : Nat) (xs : List Trio) : Prop :=
  ∃ (b : Bool) (front a c l u pairs tail : List Trio),
    xs = front++a++c++l++u++pairs++tail ∧ front.length = 7 ∧
    Row n 2 (label (n+1) b 3) a ∧
    Row n (3+a.length) (UpperSteps.edge (n+1)) c ∧
    Row n (4+a.length+c.length) (branch (n+1)) l ∧
    Row n (5+a.length+c.length+l.length) (up (B (n+1))) u ∧
    Row n (6+a.length+c.length+l.length+u.length) (B (n+1)) pairs

theorem five (eq : n+1 = leaves-1) (opt : Opt Trio.initial TrioMore.Three (x::y::xs)) :
    Layout n (x::y::xs) := by
  have hk : 6 ≤ n+1 := by unfold leaves at eq; omega
  have h : Trio.initial = 3*(n+4)-1 := by unfold Trio.initial; unfold leaves at eq; omega
  obtain ⟨b,d,e,f,g,z,a,c,l,u,p,t,rfl,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,_⟩ :=
    SingleSide.rows eq opt
  have sz := UpperSteps.sizes (n+1)
  have ab := SingleSide.price (n+1) b 3 (by decide)
  have A := fixedRow eq (SingleSide.classOf hk b).top (r:=2) le_rfl (by omega) h₁
  have C := fixedRow eq (SingleSide.domain hk).top (r:=3+a.length) (by omega) (by omega) h₂
  have L := fixedRow eq (SideSteps.branchDomain hk).top (r:=4+a.length+c.length)
    (by omega) (by omega) h₃
  have U := fixedRow eq (SideSteps.shallowDomain hk).top (r:=5+a.length+c.length+l.length)
    (by omega) (by omega) h₄
  rw [show Trio.initial+7+a.length+c.length+l.length+u.length =
    3*(n+4)+(6+a.length+c.length+l.length+u.length) by omega] at h₅
  exact ⟨b,[x,y,d,e,f,g,z],a,c,l,u,p,t,
    by simp only [List.cons_append,List.nil_append],rfl,A,C,L,U,pairRow eq (by omega) h₅⟩

open FundingShapes
open FriedmanOrderBridge (TREE)
open StarBridge (Same image)
open Shift (Payload)

theorem uppercase {moves : List (Tree 3)} (legal : TreeLegal 1 moves)
    (opt : moves.length = TREE 3) :
    ∃ (c : Fin 3) (a : Fin 2) (w : Bi) (trios : List Trio) (pre part post : List (Tree 3)),
      Payload w ∧ moves = pre ++ (part ++ post) ∧ pre.length = 844424930131971 ∧
      Opt Trio.initial TrioMore.Three trios ∧ Layout (leaves-2) trios ∧
      List.Forall₂ (fun x U => Same (image c a w x) U) trios part := by
  obtain ⟨x,xs,play,ok,len,c,a,w,p,pre,T,ts,post,e,size,links,_,_⟩ :=
    StarBridge.block legal opt
  have o := TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len
  have ht : 42 ≤ Trio.initial := by decide
  have reach := BinaryDelay.reach ht
  have long := BinaryDelay.length ht o
  cases xs with
  | nil => rw [List.length_cons,List.length_nil] at long; omega
  | cons y ys =>
    exact ⟨c,a,w,x::y::ys,pre,T::ts,post,p,e,size,o,
      five (n:=leaves-2) rfl o,links⟩

#print axioms five
#print axioms uppercase
end TreeThree.FanCut
end
