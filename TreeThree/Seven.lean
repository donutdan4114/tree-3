import TreeThree.SixClassSeven
import TreeThree.SevenReplay

/-! Every optimal opening through the seventh move is covered by two
orders and three unordered choices of a pair of leaves. -/
namespace TreeThree.Seven
open TreeResearch GlobalExchange
open NativeBranches FundingShapes
open Small (E hit)
open SixClass (Row allowed double twoSides)
open Phase (Best Divided)
open MultiOrder (paint Only)
open FriedmanOrderBridge (TREE)
open OpeningHC (D)
open T5 (Setup)

variable {p q Y X : Small.Bi} {a z y : Bi} {xs : List Small.Bi} {i j : Fin 2}

noncomputable def leaves (z : Bi) (i j : Fin 2) := real (twoSides z i j)

private theorem swap (z : Bi) (i j : Fin 2) : E (leaves z i j) (leaves z j i) := by
  let f (k : Fin 3) : Fin 3 := if k=0 then 0 else if k=1 then 2 else 1
  apply (NativeBranches.exact ..).mp
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,f,by unfold f; decide,?_⟩
  intro k
  have h : k=0 ∨ k=1 ∨ k=2 := (by decide : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2) k
  rcases h with rfl|rfl|rfl <;> exact EChain.self _

theorem choice (r : Row p Y z) (opt : Best 7 (allowed hit p Y (double z)) (X::xs)) :
    ∃ i j : Fin 2, i ≤ j ∧ E X (leaves z i j) ∧ E (leaves z i j) X := by
  rcases SixClass.seven r opt with ⟨K,sm,f,g,e⟩|⟨i,j,e,h⟩
  · exact (SevenReplay.skip r sm f g opt e).elim
  rcases le_total i j with l|l
  · exact ⟨i,j,l,e,h⟩
  exact ⟨j,i,l,ProfileTrees.law.trans e (swap z i j),ProfileTrees.law.trans (swap z j i) h⟩

private theorem legal (s : Setup p q a z y) (i j : Fin 2) :
    allowed hit p (real (unary B y)) (double z) (leaves z i j) := by
  have small (k : Fin 2) : DPrelude.Tiny (leaf k) := by
    rcases EJPrelude.twoCases k with rfl|rfl
    · exact .blue
    exact .stem 0 (by decide)
  have ok (t : Fin 2) : DPrelude.Tiny (if t=0 then leaf i else leaf j) := by
    split <;> exact small _
  obtain ⟨h,e⟩ := T5.frameGood (xs:=fun t : Fin 2 => if t=0 then leaf i else leaf j) s ok
  exact ⟨⟨(T5.readyAt s h e).1,fun x => T5.noExtra s ok ((NativeBranches.exact ..).mpr x)⟩,
    fun x => T5.noHigh s.size ok ((NativeBranches.exact ..).mpr x)⟩

theorem valid (r : Row p Y z) (i j : Fin 2) :
    allowed hit p Y (double z) (leaves z i j) ∧ (leaves z i j).n = 7 := by
  refine ⟨?_,SixClass.twoSize r.size i j⟩
  rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact legal T5.chain i j
  exact legal T5.stars i j

def permit (A : Opening.Game) (p Y : Small.Bi) (z : Bi) (i j : Fin 2) (T : Small.Bi) :=
  allowed A p Y (double z) T ∧ ¬ E (leaves z i j) T

theorem after (opt : Best 7 (allowed hit p Y (double z)) (X::xs))
    (f : E X (leaves z i j)) (g : E (leaves z i j) X) :
    Best 8 (permit hit p Y z i j) xs := by
  have rest := MustPlay.suffix (pre:=[X]) (tail:=xs) opt
  have eq : MustPlay.remaining (allowed hit p Y (double z)) [X] = permit hit p Y z i j := by
    funext T
    apply propext
    refine ⟨fun ⟨a,b⟩ => ⟨a,fun e => b X (.head _) (ProfileTrees.law.trans f e)⟩,?_⟩
    rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro U m e
    obtain rfl := List.mem_singleton.mp m
    exact b (ProfileTrees.law.trans g e)
  rw [eq] at rest
  exact rest

theorem seventh (r : Row p Y z) (opt : Best 7 (allowed hit p Y (double z)) xs) :
    ∃ X tail i j, xs = X::tail ∧ i ≤ j ∧ E X (leaves z i j) ∧ E (leaves z i j) X ∧
      Best 8 (permit hit p Y z i j) tail := by
  obtain ⟨h,sz⟩ := valid r 0 0
  obtain ⟨X,tail,rfl⟩ := Phase.starts opt h sz.le
  obtain ⟨i,j,l,f,g⟩ := choice r opt
  exact ⟨X,tail,i,j,rfl,l,f,g,after opt f g⟩

def Starts (xs : List Small.Bi) :=
  ∃ x y a b c d tail p Y z i j, xs=x::y::a::b::c::d::tail ∧
    (E x D.1 ∧ E D.1 x) ∧ (E y D.2 ∧ E D.2 y) ∧
    Row p Y z ∧ DFour.Wins p ∧ (E a p ∧ E p a) ∧
    (E b Y ∧ E Y b) ∧ (E c (double z) ∧ E (double z) c) ∧
    i ≤ j ∧ (E d (leaves z i j) ∧ E (leaves z i j) d) ∧
    Best 8 (permit hit p Y z i j) tail

theorem forced (h : SixClass.Starts xs) : Starts xs := by
  obtain ⟨x,y,a,b,c,rest,p,Y,z,rfl,hx,hy,r,w,u,v,s,opt⟩ := h
  obtain ⟨d,tail,i,j,rfl,l,f,g,last⟩ := seventh r opt
  exact ⟨x,y,a,b,c,d,tail,p,Y,z,i,j,rfl,hx,hy,r,w,u,v,s,l,⟨f,g⟩,last⟩

theorem three {xs : List (TreeResearch.Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (first : TreeResearch.Tree 3) (d : Fin 3) (ys : List Small.Bi) (a : Fin 2)
      (p : List Small.Bi) (rest : List (TreeResearch.Tree 1)),
      xs = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = p ++ rest.map (MultiOrder.mono 1) ∧
      Starts p ∧ Divided 0 p rest := by
  obtain ⟨first,d,ys,a,p,rest,eq,size,pure,v,start,div⟩ := SixClass.three legal opt
  exact ⟨first,d,ys,a,p,rest,eq,size,pure,v,forced start,div⟩

#print axioms choice
#print axioms valid
#print axioms seventh
#print axioms three
end TreeThree.Seven
