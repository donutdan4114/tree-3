import TreeThree.OneCoverReplay

/-! A single cover suffices to force a nonminimum upper as the
first move. No interpolation or ordering among the uppers is used. -/
noncomputable section
namespace TreeThree.OneCover
open TreeResearch GlobalExchange
open ProfileTrees (E)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (top mid)
open LeastUpper (Fixed Game Above)
open MiddleSingle (Large Single line)
open MiddlePacket (R)
variable {k s r t n i j : Nat} {L C D W T V U T' V' : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}
variable {P : Tree 1 → Prop}

structure Class (k : Nat) (L : Tree 1) (P : Tree 1 → Prop) : Prop where
  base : P L
  some : ∃ W, LeastUpper.Cover L P W
  good : ∀ {W}, P W → top k W ∧ E L W

theorem Class.top (a : Class k L P) : MarkedCut.top k L := (a.good a.base).1

theorem Class.above (a : Class k L P) (g : Game k P x) : Above k L x := by
  obtain ⟨W,T,V,h,w,t,v⟩ := g
  exact ⟨W,T,V,h,(a.good w).1,t,v,(a.good w).2⟩

theorem Class.start (a : Class k L P) (hk : 6 ≤ k)
    (p : Play (3*(k+3)+2) ys) (h : ∀ y ∈ ys, MiddleCut.Pairs k y) :
    ∃ zs, Play (L.n+2*(k+3)+1) zs ∧ (∀ z ∈ zs, Game k P z) ∧ zs.length = ys.length+1 := by
  rw [LeastUpper.pairsEq hk] at h
  obtain ⟨ws,q,f,len,_⟩ := LeastUpper.fixedTransfer (t:=L.n+2*(k+3)+1+1) a.top p h
    (by rw [bSize]; omega)
  obtain ⟨W,w,sz⟩ := a.some
  have j := JointWarm.mid hk
  refine ⟨![W,J k,J k]::ws,⟨by rw [cost3,jSize,sz]; omega,?_,q⟩,
    List.forall_mem_cons.mpr ⟨⟨_,_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,w,j,j⟩,?_⟩,
      by rw [List.length_cons,len]⟩
  · intro x m e
    obtain ⟨T,V,g,t,v⟩ := f x m
    exact noSmall (by omega : L.n < W.n) (((MarkedCut.order (a.good w).1 t v).mp
      (TrioNext.law.trans e g.1)).1)
  intro x m
  obtain ⟨T,V,g,t,v⟩ := f x m
  exact ⟨_,_,_,g,a.base,t,v⟩

def Enough (k s : Nat) := (k+1)*(s+1)+4*s < 2^(1000*Trio.initial)

theorem enough (eq : k = leaves-1) (small : s ≤ 8*(k+3)) : Enough k s := by
  have h := (LeastUpper.early eq le_rfl small).1
  unfold Enough
  omega

theorem exclude (eq : k = leaves-1) (a : Class k L P) (budget : s = L.n+2*(k+3)+1)
    (big : Enough k s) (opt : Opt s (Game k P) (x::xs)) (d : mid k D)
    (g : Both x ![L,J k,D]) : False := by
  have hk : 6 ≤ k := by subst k; decide
  obtain ⟨ws,p,len,h⟩ := PairStart.runPrefix eq (n:=(k+1)*(s+1)+4*s) big
  obtain ⟨ys,q,l,b⟩ := replay hk a.top d ((TrioNext.mono g.2).trans opt.1.1) opt.1.2.2
    (fun y m => a.above (opt.2.1 y (.tail _ m)))
    (fun y m e => opt.1.2.1 y m (TrioNext.law.trans g.1 e))
    (by omega : (k+1)*(s+1)+4*s ≤ 3*(k+3)+2+ws.length)
  have run := DecimalExchange.join p q (fun u i v j e => (b v j).2 ((h u i).2.map e))
  obtain ⟨zs,z,f,r⟩ := a.start hk run (List.forall_mem_append.mpr
    ⟨fun u i => (h u i).1,fun v j => (b v j).1⟩)
  rw [←budget] at z
  have cap := opt.2.2 _ z f
  rw [r,List.length_append,l,List.length_cons] at cap
  have := Nat.le_mul_of_pos_left xs.length (by omega : 0 < k+1)
  omega

#print axioms Class.top
#print axioms Class.above
#print axioms Class.start
#print axioms enough
#print axioms exclude
end TreeThree.OneCover
end
