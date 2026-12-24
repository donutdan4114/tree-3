import TreeThree.SingleSideSplit

/-! Realize either surviving type with the same row lengths. -/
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

def beginRow (k : Nat) (b : Bool) (xs : List Trio) :=
  term k (label k (!b) 3) :: term k (label k b 4) :: xs

theorem asGame (w : One k W) (f : Fixed k W x) : Game k (One k) x := by
  obtain ⟨T,V,g,t,v⟩ := f
  exact ⟨_,_,_,g,w,t,v⟩

theorem choose (eq : k = leaves-1) (b : Bool)
    (opt : Opt (Trio.initial+5) (Game k (One k)) xs) :
    ∃ ys, Opt (Trio.initial+5) (Game k (One k)) (beginRow k b ys) ∧
      (beginRow k b ys).length = xs.length := by
  have hk : 6 ≤ k := by subst k; decide
  have tt : Trio.initial = 3*k+8 := by subst k; decide
  have sz := sizes k
  obtain ⟨a,x,y,front,back,rfl,_,_,h,g,_,_⟩ := split eq opt
  have wa := (deep hk (!b) (i:=3) le_rfl (by decide)).1
  have wb := (deep hk b (i:=4) (by decide) le_rfl).1
  have wc := (deep hk b (i:=3) le_rfl (by decide)).1
  have pa := price k (!b) 3 (by decide)
  have pb := price k b 4 (by decide)
  have pc := price k b 3 (by decide)
  have u := (domain hk).good wa
  have v := (domain hk).good wb
  have w := (domain hk).good wc
  obtain ⟨us,p,m,l,_⟩ := LeastUpper.fixedTransfer (t:=Trio.initial+7) w.1 h.1 h.2.1
    (by rw [pc,price k a 3 (by decide)])
  have tail : Play (Trio.initial+7+us.length) back := l.symm ▸ g.1
  have play := DecimalExchange.join p tail (fun y i z j => UpperSteps.avoid w.1 (m y i)
    (g.2.1 z j) (noSmall (by omega)))
  have reject {W} (z : top k W) (e : ¬ E W (label k b 3)) (s : (edge k).n < W.n)
      (q) (j : q ∈ us++back) : ¬ Match (term k W) q := by
    rcases List.mem_append.mp j with i|i
    · exact UpperSteps.avoid z (UpperSteps.termFixed hk _) (m q i) e
    exact UpperSteps.avoid z (UpperSteps.termFixed hk _) (g.2.1 q i) (noSmall s)
  have len : (beginRow k b (us++back)).length = ((x::y::front)++back).length := by
    simp only [beginRow,List.length_cons,List.length_append]; omega
  refine ⟨us++back,⟨?_,?_,by rw [len]; exact opt.2.2⟩,len⟩
  · refine ⟨?_,?_,?_,reject v.1 (noSmall (by omega)) (by omega),play⟩
    · rw [term,cost3,jSize]; omega
    · intro q j
      rcases List.mem_cons.mp j with rfl|i
      · exact UpperSteps.avoid u.1 (UpperSteps.termFixed hk _) (UpperSteps.termFixed hk _) (distinct _ _ _)
      exact reject u.1 (distinct _ _ _) (by omega) q i
    rw [term,cost3,jSize]; omega
  exact List.forall_mem_cons.mpr ⟨asGame wa (UpperSteps.termFixed hk _),
    List.forall_mem_cons.mpr ⟨asGame wb (UpperSteps.termFixed hk _),
      List.forall_mem_append.mpr ⟨fun q j => asGame wc (m q j),
        fun q j => asGame (edgeBase hk) (g.2.1 q j)⟩⟩⟩

#print axioms asGame
#print axioms choose
end TreeThree.SingleSide
end
