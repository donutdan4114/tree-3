import TreeThree.SideStepsLong

/-! After both lower rows have been set aside, two tips are compulsory. -/
noncomputable section
namespace TreeThree.SideSteps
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

def One (k : Nat) (W : Tree 1) := Many k W ∧ ¬ E (side k) W

theorem restrict {W : Tree 1} (w : Many k W)
    (g : Both x (term k W)) :
    Live (Game k (Many k)) [x] = Game k (fun T => Many k T ∧ ¬ E W T) := by
  funext y
  apply propext
  constructor
  · rintro ⟨⟨U,T,V,h,u,t,v⟩,miss⟩
    exact ⟨_,_,_,h,⟨u,fun e => miss _ (.head _)
      (TrioNext.law.trans g.1 (TrioNext.law.trans (MixOrder.vec e t.1 v.1) h.2))⟩,t,v⟩
  rintro ⟨U,T,V,h,⟨u,m⟩,t,v⟩
  refine ⟨⟨_,_,_,h,u,t,v⟩,?_⟩
  intro z i e
  rw [List.mem_singleton.mp i] at e
  exact m (((MarkedCut.order w.1.1.1.1 t v).mp
    (TrioNext.law.trans g.2 (TrioNext.law.trans e h.1))).1)

theorem choose (hk : 6 ≤ k) (budget : s = 3*k+12)
    (p : Game k (Many k) x) (l : cost x ≤ s) :
    Both x (term k (edge k)) ∨ Both x (term k (side k)) := by
  obtain ⟨W,T,V,g,w,t,v⟩ := p
  have z := sizes k
  have u := w.2
  have a := ProfileTrees.mono t.1
  have b := ProfileTrees.mono v.1
  rw [jSize] at a b
  rw [g.price] at l
  have h {L : Tree 1} (e : E L W) (m : L.n = k+6) : Both x (term k L) :=
    ⟨TrioNext.law.trans g.1 (MixOrder.vec (TrioNext.reverse e (by omega))
      (TrioNext.reverse t.1 (by rw [jSize]; omega)) (TrioNext.reverse v.1 (by rw [jSize]; omega))),
     TrioNext.law.trans (MixOrder.vec e t.1 v.1) g.2⟩
  exact (alternatives hk w).imp (fun e => h e (by omega)) (fun e => h e (by omega))

theorem first (eq : k = leaves-1) (opt : Opt (Trio.initial+4) (Game k (Many k)) xs) :
    ∃ x tail, xs = x::tail ∧ Both x (term k (side k)) ∧
      Opt (Trio.initial+5) (Game k (One k)) tail := by
  have hk : 6 ≤ k := by subst k; decide
  have budget : Trio.initial+4 = 3*k+12 := by subst k; decide
  cases xs with
  | nil =>
    have h : Play (Trio.initial+4) [term k (side k)] :=
      ⟨by rw [term,cost3,sideSize,jSize]; omega,by simp,trivial⟩
    have cap := opt.2.2 _ h (List.forall_mem_cons.mpr ⟨termGood hk (sideBig hk),by simp⟩)
    simp at cap
  | cons x xs =>
    have t := TrioNext.Opt.suffix (pre:=[x]) (tail:=xs) opt
    rcases choose hk budget (opt.2.1 _ (.head _)) opt.1.1 with g|g
    · rw [restrict (edgeBig hk) g] at t
      obtain ⟨ys,p,u,l⟩ := longer eq t
      exact (not_le_of_gt l (opt.2.2 ys p u)).elim
    rw [restrict (sideBig hk) g] at t
    exact ⟨_,_,rfl,g,t⟩

#print axioms restrict
#print axioms choose
#print axioms first
end TreeThree.SideSteps
end
