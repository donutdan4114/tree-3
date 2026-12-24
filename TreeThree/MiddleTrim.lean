import TreeThree.MiddleBase

/-! Between two product triples, the upper coordinate can neither
change kind nor pass to a middle slot. -/
noncomputable section
namespace TreeThree.MiddleCut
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
variable {k s r : Nat} {C D W T V : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}

theorem productThree (hk : 6 ≤ k) (a : Product k x) : Three x := by
  intro i
  rcases a.marked i with h|h
  · exact le_trans (by rw [bSize]; omega) (ProfileTrees.mono h)
  exact le_trans (by rw [jSize]; omega) (ProfileTrees.mono h)

theorem between (hk : 6 ≤ k) (a : Product k x) (b : Product k z)
    (e : Match x y) (f : Match y z) : Product k y := by
  have h := MarkedCut.product (y:=![J k,J k,J k]) hk
    ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩
  have m := a.marked.map e
  have three : Three y := by
    intro i
    rcases m i with g|g
    · exact le_trans (by rw [bSize]; omega) (ProfileTrees.mono g)
    exact le_trans (by rw [jSize]; omega) (ProfileTrees.mono g)
  rw [←h] at b ⊢
  exact ⟨⟨⟨three,fun l => b.1.1.2 (TrioNext.law.trans l f)⟩,m⟩,
    fun p t l => b.2 p t (TrioNext.law.trans l f)⟩

theorem shrink (hk : 6 ≤ k) (a : Strict k x) :
    ∃ y, Strict k y ∧ cost y = 3*k+10 ∧ Match y x := by
  obtain ⟨⟨W,T,V,g,w,t,v⟩,n⟩ := a
  have l := (raised g w t v).mp n
  obtain ⟨sub⟩ := w.1
  obtain ⟨U,sz,e,f,_⟩ := MarkedPruning.interpolate sub
    (Nat.le_succ (B k).n) l
  have u : top k U := ⟨⟨e⟩,fun m => w.2 (ProfileTrees.law.trans m ⟨f⟩)⟩
  let y : Trio := ![U,J k,J k]
  have p : Product k y := ⟨_,_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,
    u,JointWarm.mid hk,JointWarm.mid hk⟩
  refine ⟨y,⟨p,⟨0,⟨e⟩,?_⟩⟩,?_,TrioNext.law.trans (MixOrder.vec ⟨f⟩ t.1 v.1) g.2⟩
  · change (B k).n < U.n
    omega
  unfold y
  rw [cost3,sz,bSize,jSize]
  omega

theorem reserve (hk : 6 ≤ k) (big : 3*k+10 ≤ s) (a : Strict k x) (more : s < cost x) :
    ∃ ws, Play s ws ∧ ws.length+(3*k+9) = s ∧ ∀ w ∈ ws, Strict k w ∧ Match w x := by
  obtain ⟨y,b,l,e⟩ := shrink hk a
  obtain ⟨p,xs,play,_,len,h⟩ := MarkedTrim.chain (productThree hk a.1) (productThree hk b.1)
    e (by omega : cost y ≤ s) more.le
  refine ⟨p::xs,play,by omega,?_⟩
  intro w m
  obtain ⟨_,g,f,_⟩ := h w m
  exact ⟨⟨between hk b.1 a.1 g f,b.2.map g⟩,f⟩

theorem warm (eq : k = leaves-1) :
    ∃ ws, Play (Trio.initial+2) ws ∧ 2^(1000*Trio.initial) ≤ ws.length ∧
      ∀ x ∈ ws, Strict k x := by
  have hk : 6 ≤ k := by subst k; decide
  obtain ⟨P,ws,play,len,h⟩ := JointWarm.rows hk
  have t : Trio.initial = 3*k+8 := by subst k; decide
  refine ⟨ws,by rw [t]; exact play,len,?_⟩
  intro x m
  obtain ⟨T,W,rfl,a,b,_⟩ := h x m
  have g : Both (JointWarm.row k T W) ![W,T,J k] := by
    apply MixOrder.both (f:=![2,1,0]) (by decide)
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  exact ⟨⟨_,_,_,g,⟨b.1,b.2.2⟩,a,JointWarm.mid hk⟩,⟨2,b.1,b.2.1⟩⟩

#print axioms productThree
#print axioms between
#print axioms shrink
#print axioms reserve
#print axioms warm
end TreeThree.MiddleCut
end
