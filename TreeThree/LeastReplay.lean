import TreeThree.MiddleLength

/-! Replay at a least upper L. The literal B images are first constructed
with the original allowance. Replacing just that distinguished arm by L
costs at most three vertices and preserves both packet tests. -/
noncomputable section
namespace TreeThree.LeastUpper
open TreeResearch
open ProfileTrees (E)
open QuadPhase (Trio Match Play cost)
open StarWarm (B)
open UnaryWarm (bSize cost3)
open MixOrder (Both)
open MarkedCut (Product mid top)
open MiddlePacket (R)

variable {k s r : Nat} {L C D P Q T V : Tree 1} {x y p q : Trio} {xs : List Trio}

/-- Each source has a distinguished upper receiving L. -/
def Above (k : Nat) (L : Tree 1) (x : Trio) :=
  ∃ W T V, Both x ![W,T,V] ∧ top k W ∧ mid k T ∧ mid k V ∧ E L W

theorem Above.product (h : Above k L x) : Product k x := by
  obtain ⟨W,T,V,g,w,t,v,_⟩ := h
  exact ⟨W,T,V,g,w,t,v⟩

theorem aboveOfSlot (u : top k L) (a : Product k x) (hit : ∃ i, E L (x i)) :
    Above k L x := by
  obtain ⟨W,T,V,g,w,t,v⟩ := a
  refine ⟨W,T,V,g,w,t,v,?_⟩
  obtain ⟨i,h⟩ := hit
  obtain ⟨f,_,e⟩ := g.1
  have l := ProfileTrees.law.trans h (e i)
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) (f i) with m|m|m
  · rw [m] at l; exact l
  · rw [m] at l; exact (t.2 (ProfileTrees.law.trans u.1 l)).elim
  rw [m] at l
  exact (v.2 (ProfileTrees.law.trans u.1 l)).elim

theorem Above.avoid (hk : 6 ≤ k) (h : Above k L x) (miss : ¬ Match ![L,C,D] x) :
    ¬ Match ![B k,C,D] x := by
  obtain ⟨W,T,V,g,_,t,v,w⟩ := h
  intro e
  have pair := ((MarkedCut.order (MiddleCut.bTop hk) t v).mp (TrioNext.law.trans e g.1)).2
  exact miss (TrioNext.law.trans (MixOrder.either w pair) g.2)

/-- A new term has the given least upper, and it excludes the two
strict extensions of R used by the large-allowance fillers. -/
def Output (k : Nat) (L C : Tree 1) (p : Trio) :=
  ∃ P Q, Both p ![L,P,Q] ∧ mid k P ∧ mid k Q ∧
    ∀ T V, mid k T → mid k V → E (R k C) T → E (R k C) V →
      (R k C).n < T.n → (R k C).n < V.n → ¬ Match ![L,T,V] p

private def Change (k : Nat) (L : Tree 1) (x p : Trio) :=
  ∃ P Q, Both x ![B k,P,Q] ∧ mid k P ∧ mid k Q ∧ p = ![L,P,Q]

private theorem changePrice (lb : L.n ≤ k+6) (a : Change k L x p) :
    cost p ≤ cost x+3 := by
  obtain ⟨P,Q,g,_,_,rfl⟩ := a
  rw [g.price,cost3,bSize]
  omega

private theorem changeBack (u : top k L) (a : Change k L x p)
    (b : Change k L y q) (e : Match p q) : Match x y := by
  obtain ⟨P,Q,g,_,_,rfl⟩ := a
  obtain ⟨T,V,h,t,v,rfl⟩ := b
  exact g.wrap h (ProfileTrees.law.refl _) ((MarkedCut.order u t v).mp e).2

private theorem changeOutput (u : top k L) (a : Change k L x p)
    (safe : ∀ T V, E (R k C) T → E (R k C) V →
      (R k C).n < T.n → (R k C).n < V.n → ¬ Match ![B k,T,V] x) :
    Output k L C p := by
  obtain ⟨P,Q,g,t,v,rfl⟩ := a
  refine ⟨P,Q,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,t,v,?_⟩
  intro T V _ _ i j l r e
  have arms := ((MarkedCut.order u t v).mp e).2
  exact safe T V i j l r (TrioNext.law.trans
    (MixOrder.either (ProfileTrees.law.refl _) arms) g.2)

theorem replay (hk : 6 ≤ k) (u : top k L) (lb : L.n ≤ k+6) (c : mid k C) (d : mid k D)
    (size : cost ![L,C,D] ≤ s) (play : Play (s+1) xs)
    (all : ∀ x ∈ xs, Above k L x) (avoid : ∀ x ∈ xs, ¬ Match ![L,C,D] x)
    (fit : (k+1)*(s+1)+4*s+3 ≤ r) :
    ∃ ys, Play r ys ∧ ys.length = (k+1)*xs.length ∧ ∀ p ∈ ys, Output k L C p := by
  have cap : cost ![B k,C,D] ≤ s := (TrioNext.mono
    (MixOrder.vec u.1 (ProfileTrees.law.refl C) (ProfileTrees.law.refl D))).trans size
  obtain ⟨ws,leg,len,ok⟩ := MiddleCut.replay hk c d cap play
    (fun x m => (all x m).product) (fun x m => (all x m).avoid hk (avoid x m))
    (le_refl _)
  have has (x) (m : x ∈ ws) : ∃ p, Change k L x p := by
    obtain ⟨P,Q,g,t,v,_⟩ := (ok x m).1.orient
    exact ⟨_,P,Q,g,t,v,rfl⟩
  obtain ⟨ys,after,l,seen⟩ := Slot.replay (I:=Change k L)
    (fun a => changePrice lb a) (fun a b => changeBack u a b) leg has fit
  refine ⟨ys,after,l.trans len,?_⟩
  intro p m
  obtain ⟨x,n,a⟩ := seen p m
  exact changeOutput u a (ok x n).2

theorem replayOfSlot (hk : 6 ≤ k) (u : top k L) (lb : L.n ≤ k+6)
    (c : mid k C) (d : mid k D) (size : cost ![L,C,D] ≤ s) (play : Play (s+1) xs)
    (all : ∀ x ∈ xs, Product k x) (hit : ∀ x ∈ xs, ∃ i, E L (x i))
    (avoid : ∀ x ∈ xs, ¬ Match ![L,C,D] x) (fit : (k+1)*(s+1)+4*s+3 ≤ r) :
    ∃ ys, Play r ys ∧ ys.length = (k+1)*xs.length ∧ ∀ p ∈ ys, Output k L C p :=
  replay hk u lb c d size play (fun x m => aboveOfSlot u (all x m) (hit x m)) avoid fit


#print axioms Above.product
#print axioms aboveOfSlot
#print axioms Above.avoid
#print axioms replay
#print axioms replayOfSlot
end TreeThree.LeastUpper
end
