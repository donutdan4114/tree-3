import TreeThree.SingleSideClass

/-! At excess one above the two-vertex side, both choices leave
one move and then a whole pair row on the opposite type. -/
noncomputable section
namespace TreeThree.SingleSide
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
open GuardPair (fork forkSize)
open RayShape (node up upSize tip bush upIn tipIn bushSize tipSize project)
open LeastUpper (Cover Domain)
open MiddleCut (Strict start)
open StarWarm (more)
open UpperSteps (After Shallow branch edge double sizes term)
open FiveRows (side sideSize)
open SideSteps (One Many)
open RayShape (ray chain)
variable {b : Bool}

theorem opp (hk : 6 ≤ k) (w : Deep k W) (e : W.n = k+7) :
    ∃ b, E W (label k (!b) 3) ∧ E (label k (!b) 3) W := by
  obtain ⟨a,g⟩ := either hk w
  refine ⟨!a,?_⟩
  rw [Bool.not_not]
  exact ⟨TrioNext.reverse g (by rw [price _ _ _ (by decide),e]),g⟩

theorem nextGame (hk : 6 ≤ k) (w : Deep k W) (g : Both x (term k W))
    (l : E W (label k (!b) 3)) (r : E (label k (!b) 3) W) :
    Live (Game k (Deep k)) [x] = Game k (Tail k b) := by
  funext y
  apply propext
  constructor
  · rintro ⟨⟨U,T,V,h,u,t,v⟩,miss⟩
    exact ⟨_,_,_,h,⟨u,fun e => miss _ (.head _)
      (TrioNext.law.trans g.1 (TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.trans l e)
        t.1 v.1) h.2))⟩,t,v⟩
  rintro ⟨U,T,V,h,⟨u,m⟩,t,v⟩
  refine ⟨⟨_,_,_,h,u,t,v⟩,?_⟩
  intro z i e
  rw [List.mem_singleton.mp i] at e
  exact m (ProfileTrees.law.trans r (((MarkedCut.order ((domain hk).good w.1).1 t v).mp
    (TrioNext.law.trans g.2 (TrioNext.law.trans e h.1))).1))

theorem start (eq : k = leaves-1) (opt : Opt (Trio.initial+5) (Game k (Deep k)) xs) :
    ∃ b x tail, xs = x::tail ∧ Both x (term k (label k (!b) 3)) ∧
      Opt (Trio.initial+6) (Game k (Tail k b)) tail := by
  have hk : 6 ≤ k := by subst k; decide
  have tt : Trio.initial = 3*k+8 := by subst k; decide
  cases xs with
  | nil =>
    have p : Play (Trio.initial+5) [term k (label k true 3)] :=
      ⟨by rw [term,cost3,jSize,price _ _ _ (by decide)]; omega,by simp,trivial⟩
    have j := JointWarm.mid hk
    have cap := opt.2.2 _ p (List.forall_mem_cons.mpr
      ⟨⟨_,_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,deep hk true le_rfl (by decide),j,j⟩,by simp⟩)
    simp at cap
  | cons x xs =>
    obtain ⟨W,T,V,g,w,t,v⟩ := opt.2.1 x (.head _)
    have a := ProfileTrees.mono t.1
    have c := ProfileTrees.mono v.1
    have size := opt.1.1
    rw [g.price] at size
    have z := w.2
    have := sizes k
    have := jSize k
    obtain ⟨b,l,r⟩ := opp hk w (by omega)
    have u : Both x (term k W) :=
      ⟨TrioNext.law.trans g.1 (MixOrder.vec (ProfileTrees.law.refl _)
        (TrioNext.reverse t.1 (by omega)) (TrioNext.reverse v.1 (by omega))),
       TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) t.1 v.1) g.2⟩
    have h := TrioNext.Opt.suffix (pre:=[x]) (tail:=xs) opt
    rw [nextGame hk w u l r] at h
    exact ⟨_,_,_,rfl,⟨TrioNext.law.trans u.1 (MixOrder.vec l (ProfileTrees.law.refl _)
      (ProfileTrees.law.refl _)),TrioNext.law.trans (MixOrder.vec r (ProfileTrees.law.refl _)
      (ProfileTrees.law.refl _)) u.2⟩,h⟩

#print axioms opp
#print axioms nextGame
#print axioms start
end TreeThree.SingleSide
end
