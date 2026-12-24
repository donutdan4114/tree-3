import TreeThree.MarkedSplit

/-! With the initial all-elongated triple removed the marked game
has a distinguished upper arm and an unordered pair of middle arms. -/
noncomputable section
namespace TreeThree.MarkedCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush up upIn upSize)
open StarWarm (A B J leaves high fitsA)
open UnaryWarm (aSize bSize jSize Quiet cost3)
open GuardPair (fork left forkSize)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt)
open JointPack (Marked)
open StarSpare (High)
open MixOrder (Both)
variable {k s r : Nat} {C V L T W U : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}

def top (k : Nat) (W : Tree 1) := E (B k) W ∧ ¬ E (J k) W
def mid (k : Nat) (T : Tree 1) := E (J k) T ∧ ¬ E (B k) T
def Product (k : Nat) (x : Trio) :=
  ∃ W T V, Both x ![W,T,V] ∧ top k W ∧ mid k T ∧ mid k V

def finish (k : Nat) : Trio := ![B k,J k,J k]

theorem Product.least (h : Product k x) : Match (finish k) x := by
  obtain ⟨W,T,V,g,w,t,v⟩ := h
  exact TrioNext.law.trans (MixOrder.vec w.1 t.1 v.1) g.2

theorem finishOK (hk : 6 ≤ k) : Product k (finish k) := by
  have u := (MixedWarm.kitX hk).bn
  have j : mid k (J k) := ⟨ProfileTrees.law.refl _,u⟩
  exact ⟨_,_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,
    ⟨ProfileTrees.law.refl _,fun h => u (TrioNext.reverse h (by rw [jSize,bSize]))⟩,j,j⟩

theorem Product.marked (h : Product k x) : Marked k x := by
  obtain ⟨W,T,V,g,w,t,v⟩ := h
  apply JointPack.Marked.map _ g.2
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact .inl w.1
  · exact .inr t.1
  exact .inr v.1

theorem product (hk : 6 ≤ k) (h : Both y ![J k,J k,J k]) :
    TrioNext.Live (Early k) [y] = Product k := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨⟨_,a⟩,m⟩,miss⟩
    have b : ¬ Match ![J k,J k,J k] x := fun e => miss y (.head _) (TrioNext.law.trans h.1 e)
    have some : ∃ i, E (B k) (x i) := by
      by_contra! n
      exact b (StarSpare.send (fun i => (m i).resolve_left (n i))
        ((m 0).resolve_left (n 0)))
    obtain ⟨i,s⟩ := some
    obtain ⟨T,V,g,t,v,l,r⟩ := JointPack.only (DoubleStar.allHigh m) m a s
    exact ⟨_,_,_,g,⟨s,fun u => b (TrioNext.law.trans (MixOrder.vec u l r) g.2)⟩,
      ⟨l,t⟩,⟨r,v⟩⟩
  intro f
  have mark := f.marked
  obtain ⟨W,T,V,g,w,t,v⟩ := f
  have n : 3 ≤ (A k).n := by rw [aSize]; omega
  refine ⟨⟨⟨fun i => n.trans (ProfileTrees.mono (DoubleStar.allHigh mark i)),?_⟩,mark⟩,?_⟩
  · intro e
    obtain ⟨i,j,ne,l,r⟩ := (DoubleStar.two k).map (TrioNext.law.trans e g.1)
    have only (i) (e : E (B k) (![W,T,V] i)) : i = 0 := by
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
      · rfl
      · exact (t.2 e).elim
      exact (v.2 e).elim
    exact ne ((only _ l).trans (only _ r).symm)
  intro p l e
  rw [List.mem_singleton.mp l] at e
  have j : High (J k) ![J k,J k,J k] := JointWarm.allJ k
  exact w.2 (j.map (TrioNext.law.trans h.2 (TrioNext.law.trans e g.1)) 0)

theorem order {W' T' V' : Tree 1} (w : top k W) (t : mid k T') (v : mid k V') :
    Match ![W,T,V] ![W',T',V'] ↔
    E W W' ∧ ((E T T' ∧ E V V') ∨ (E T V' ∧ E V T')) := by
  refine ⟨?_,fun h => MixOrder.either h.1 h.2⟩
  rintro ⟨f,inj,h⟩
  have z : f 0 = 0 := by
    have e := h 0
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) (f 0) with l|l|l
    · exact l
    · rw [l] at e
      exact (t.2 (ProfileTrees.law.trans w.1 e)).elim
    rw [l] at e
    exact (v.2 (ProfileTrees.law.trans w.1 e)).elim
  exact DoubleStar.fixed inj z h

#print axioms Product.least
#print axioms finishOK
#print axioms Product.marked
#print axioms product
#print axioms order
end TreeThree.MarkedCut
end
