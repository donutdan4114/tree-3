import TreeThree.NineGap

/-! The ninth play is forced in each opening. -/
namespace TreeThree.Nine
open TreeResearch GlobalExchange
open FundingShapes (Bi unary B)
open NativeBranches (real)
open Small (E hit)
open OpeningHC (D)
open Opening (Game)
open Seven (leaves)
open SixClass (double)
open Phase (Best Divided)
open MultiOrder (Only paint)
open NineCover (Candidate)
open FriedmanOrderBridge (TREE)

variable {p Y T : Small.Bi} {w z : Bi} {xs : List Small.Bi} {u : Candidate}

theorem rest (opt : Best 9 (Allowed p Y w) (T::xs))
    (e : E T (choice (unary B w) u)) (f : E (choice (unary B w) u) T) :
    Best 10 (permit hit p Y w u) xs := by
  have tail := MustPlay.suffix (pre:=[T]) (tail:=xs) opt
  have eq : MustPlay.remaining (Allowed p Y w) [T] = permit hit p Y w u := by
    funext U
    apply propext
    refine ⟨fun ⟨a,b⟩ => ⟨a,fun c => b T (.head _) (ProfileTrees.law.trans e c)⟩,?_⟩
    rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro V m c
    obtain rfl := List.mem_singleton.mp m
    exact b (ProfileTrees.law.trans f c)
  rw [eq] at tail
  exact tail

theorem ninth (r : Shift.Order p Y w) (opt : Best 9 (Allowed p Y w) xs) :
    ∃ T tail, xs = T::tail ∧ E T (choice (unary B w) .twin) ∧
      E (choice (unary B w) .twin) T ∧ Best 10 (permit hit p Y w .twin) tail := by
  obtain ⟨T,tail,rfl⟩ := NineTime.existsFirst r opt
  obtain ⟨e,f⟩ := first r opt
  exact ⟨_,_,rfl,e,f,rest opt e f⟩

def Starts (xs : List Small.Bi) :=
  ∃ x y a b c d U T tail p Y w, xs=x::y::a::b::c::d::U::T::tail ∧
    (E x D.1 ∧ E D.1 x) ∧ (E y D.2 ∧ E D.2 y) ∧
    Shift.Order p Y w ∧ DFour.Wins p ∧ (E a p ∧ E p a) ∧ (E b Y ∧ E Y b) ∧
    (E c (double (unary B w)) ∧ E (double (unary B w)) c) ∧
    (E d (leaves (unary B w) 0 0) ∧ E (leaves (unary B w) 0 0) d) ∧
    U.n = 8 ∧ (E U (Eight.choice (unary B w) .bgg) ∧ E (Eight.choice (unary B w) .bgg) U) ∧
    T.n = 9 ∧ (E T (choice (unary B w) .twin) ∧ E (choice (unary B w) .twin) T) ∧
    Best 10 (permit hit p Y w .twin) tail

theorem forced (h : EightFinal.Starts xs) : Starts xs := by
  obtain ⟨x,y,a,b,c,d,U,ys,p,Y,w,rfl,hx,hy,r,win,ea,eb,ec,ed,sz,eu,opt⟩ := h
  obtain ⟨T,tail,rfl⟩ := NineTime.existsFirst r opt
  obtain ⟨e,f⟩ := first r opt
  have n := (NineTime.first r opt).2
  exact ⟨x,y,a,b,c,d,U,T,tail,p,Y,w,rfl,hx,hy,r,win,ea,eb,ec,ed,sz,eu,n,⟨e,f⟩,rest opt e f⟩

theorem three {xs : List (TreeResearch.Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (first : TreeResearch.Tree 3) (d : Fin 3) (ys : List Small.Bi) (a : Fin 2)
      (p : List Small.Bi) (tail : List (TreeResearch.Tree 1)),
      xs = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = p ++ tail.map (MultiOrder.mono 1) ∧
      Starts p ∧ Divided 0 p tail := by
  obtain ⟨first,d,ys,a,p,tail,eq,size,pure,v,start,div⟩ := EightFinal.three legal opt
  exact ⟨first,d,ys,a,p,tail,eq,size,pure,v,forced start,div⟩

#print axioms ninth
#print axioms three
end TreeThree.Nine
