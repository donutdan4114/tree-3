import TreeThree.EightReplay
import TreeThree.EightTime
import TreeThree.EightValid

/-! Six candidates in each of the two normalized rows. In a maximum
continuation the eighth move uses all eight vertices. -/
namespace TreeThree.Eight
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
open ShiftReplay (Moves)
open EightCover (Candidate)
open FriedmanOrderBridge (TREE)

variable {p Y T : Small.Bi} {w z : Bi} {xs : List Small.Bi} {u : Candidate}

def permit (A : Game) (p Y : Small.Bi) (w : Bi) (u : Candidate) (T : Small.Bi) :=
  Seven.permit A p Y (unary B w) 0 0 T ∧ ¬ E (choice (unary B w) u) T

theorem classifyEight (r : Shift.Order p Y w) (opt : Best 8 (Moves p Y w) (T::xs)) :
    T.n = 8 ∧ ∃ u : Candidate, Full u ∧
      E T (choice (unary B w) u) ∧ E (choice (unary B w) u) T := by
  obtain ⟨marked,ne⟩ := EightTime.first r opt
  obtain ⟨v,e,f⟩ := EightCover.cover r (opt.2.1 T (.head _)) opt.1.1 marked (skip r opt)
  have eq := Nat.le_antisymm (ProfileTrees.mono e) (ProfileTrees.mono f)
  change T.n = (EightCover.shape (unary B w) v).nodes.length at eq
  rw [EightCover.small r.payload.size] at eq
  split at eq
  · exact (ne eq).elim
  next other =>
    exact ⟨eq,v,⟨fun a => other (.inl a),fun a => other (.inr a)⟩,e,f⟩

theorem rest (opt : Best 8 (Moves p Y w) (T::xs))
    (e : E T (choice (unary B w) u)) (f : E (choice (unary B w) u) T) :
    Best 9 (permit hit p Y w u) xs := by
  have tail := MustPlay.suffix (pre:=[T]) (tail:=xs) opt
  have eq : MustPlay.remaining (Moves p Y w) [T] = permit hit p Y w u := by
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

theorem eighth (r : Shift.Order p Y w) (opt : Best 8 (Moves p Y w) xs) :
    ∃ T tail u, xs = T::tail ∧ T.n = 8 ∧ Full u ∧
      E T (choice (unary B w) u) ∧ E (choice (unary B w) u) T ∧
      Best 9 (permit hit p Y w u) tail := by
  obtain ⟨T,tail,rfl⟩ := EightTime.existsFirst r opt
  obtain ⟨sz,u,h,e,f⟩ := classifyEight r opt
  exact ⟨_,_,_,rfl,sz,h,e,f,rest opt e f⟩

theorem row (r : SixClass.Row p Y z) : ∃ w, z = unary B w ∧ Shift.Order p Y w := by
  rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨DPrelude.green 2,rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  exact ⟨T5.forkTop,rfl,.inr ⟨rfl,rfl,rfl⟩⟩

def Starts (xs : List Small.Bi) :=
  ∃ x y a b c d T tail p Y w u, xs=x::y::a::b::c::d::T::tail ∧
    (E x D.1 ∧ E D.1 x) ∧ (E y D.2 ∧ E D.2 y) ∧
    Shift.Order p Y w ∧ DFour.Wins p ∧ (E a p ∧ E p a) ∧ (E b Y ∧ E Y b) ∧
    (E c (double (unary B w)) ∧ E (double (unary B w)) c) ∧
    (E d (leaves (unary B w) 0 0) ∧ E (leaves (unary B w) 0 0) d) ∧
    T.n = 8 ∧ Full u ∧ (E T (choice (unary B w) u) ∧ E (choice (unary B w) u) T) ∧
    Best 9 (permit hit p Y w u) tail

theorem forced (h : BlueOnly.Starts xs) : Starts xs := by
  obtain ⟨x,y,a,b,c,d,ys,p,Y,z,rfl,hx,hy,order,win,ea,eb,ec,ed,opt⟩ := h
  obtain ⟨w,rfl,r⟩ := row order
  obtain ⟨T,tail,u,rfl,sz,h,e,f,best⟩ := eighth r opt
  exact ⟨x,y,a,b,c,d,T,tail,p,Y,w,u,rfl,hx,hy,r,win,ea,eb,ec,ed,sz,h,⟨e,f⟩,best⟩

theorem three {xs : List (Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (first : Tree 3) (d : Fin 3) (ys : List Small.Bi) (a : Fin 2)
      (p : List Small.Bi) (tail : List (Tree 1)),
      xs = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = p ++ tail.map (MultiOrder.mono 1) ∧
      Starts p ∧ Divided 0 p tail := by
  obtain ⟨first,d,ys,a,p,tail,eq,size,pure,v,start,div⟩ := Seventh.three legal opt
  exact ⟨first,d,ys,a,p,tail,eq,size,pure,v,forced start,div⟩

#print axioms classifyEight
#print axioms eighth
#print axioms three
end TreeThree.Eight
