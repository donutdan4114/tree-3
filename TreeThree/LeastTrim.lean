import TreeThree.LeastBase
noncomputable section
namespace TreeThree.LeastUpper
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush bushSize up upIn upSize)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (Product top mid Later)
variable {k s r t : Nat} {L C D W T V U : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}
variable {P : Tree 1 → Prop}

theorem between (a : Domain k L P) (hk : 6 ≤ k) (h : Game k P x) (b : Game k P z)
    (e : Match x y) (f : Match y z) : Game k P y := by
  have py := MiddleCut.between hk (h.above a).product (b.above a).product e f
  obtain ⟨W,T,V,g,w,t,v⟩ := py
  obtain ⟨W₁,T₁,V₁,g₁,w₁,t₁,v₁⟩ := h
  obtain ⟨W₂,T₂,V₂,g₂,w₂,t₂,v₂⟩ := b
  have l := ((MarkedCut.order (a.good w₁).1 t v).mp
    (TrioNext.law.trans g₁.2 (TrioNext.law.trans e g.1))).1
  have r := ((MarkedCut.order w t₂ v₂).mp
    (TrioNext.law.trans g.2 (TrioNext.law.trans f g₂.1))).1
  exact ⟨_,_,_,g,a.close w₂ (ProfileTrees.law.trans (a.good w₁).2 l) r,t,v⟩

theorem shrink (d : Domain k L P) (hk : 6 ≤ k) (a : First k L P x) :
    ∃ y, First k L P y ∧ cost y = L.n+2*(k+3)+1 ∧ Match y x := by
  obtain ⟨⟨W,T,V,g,w,t,v⟩,n⟩ := a
  have l := (high d g w t v).mp n
  obtain ⟨sub⟩ := (d.good w).2
  obtain ⟨U,sz,e,f,_⟩ := MarkedPruning.interpolate sub
    (Nat.le_succ L.n) l
  let y : Trio := ![U,J k,J k]
  have p : Game k P y := ⟨_,_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,
    d.close w ⟨e⟩ ⟨f⟩,JointWarm.mid hk,JointWarm.mid hk⟩
  refine ⟨y,⟨p,⟨0,⟨e⟩,?_⟩⟩,?_,TrioNext.law.trans (MixOrder.vec ⟨f⟩ t.1 v.1) g.2⟩
  · change L.n < U.n
    omega
  unfold y
  rw [cost3,sz,jSize]
  omega

theorem reserve (d : Domain k L P) (hk : 6 ≤ k) (big : L.n+2*(k+3)+1 ≤ s) (a : First k L P x) (more : s < cost x) :
    ∃ ws, Play s ws ∧ ws.length+L.n+2*(k+3) = s ∧ ∀ w ∈ ws, First k L P w ∧ Match w x := by
  obtain ⟨y,b,l,e⟩ := shrink d hk a
  obtain ⟨p,xs,play,_,len,h⟩ := MarkedTrim.chain (MiddleCut.productThree hk (a.1.above d).product) (MiddleCut.productThree hk (b.1.above d).product)
    e (by omega : cost y ≤ s) more.le
  refine ⟨p::xs,play,by omega,?_⟩
  intro w m
  obtain ⟨_,g,f,_⟩ := h w m
  exact ⟨⟨between d hk b.1 a.1 g f,b.2.map g⟩,f⟩

#print axioms between
#print axioms shrink
#print axioms reserve
end TreeThree.LeastUpper
end
