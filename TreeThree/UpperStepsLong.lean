import TreeThree.UpperStepsSmall

/-! Preserve both full rows and gain one turn. -/
noncomputable section
namespace TreeThree.UpperSteps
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

open FiveRows (side)

def Lead (k : Nat) (W : Tree 1) (ys : List Trio) (s : Nat) :=
  Play s ys ∧ (∀ y ∈ ys, Game k (After k) y) ∧
    ∀ y ∈ ys, ∃ U, Fixed k U y ∧ E U W

theorem avoid (a : top k W) (g : Fixed k W x) (f : Fixed k U y) (n : ¬ E W U) :
    ¬ Match x y := by
  obtain ⟨T,V,b,_,_⟩ := g
  obtain ⟨T',V',c,t,v⟩ := f
  exact fun e => n (((MarkedCut.order a t v).mp
    (TrioNext.law.trans b.2 (TrioNext.law.trans e c.1))).1)

theorem inGame (a : After k W) (g : Fixed k W x) : Game k (After k) x := by
  obtain ⟨_,_,b,t,v⟩ := g
  exact ⟨_,_,_,b,a,t,v⟩

theorem rows (hk : 6 ≤ k) (ts vs : List Trio)
    (h : Opt (s+2) (Fixed k (double k)) ts)
    (g : Opt (s+2+ts.length) (Fixed k (up (B k))) vs) :
    ∃ ys, Lead k (branch k) ys (s+3) ∧ ys.length = ts.length+vs.length := by
  have a := (leafCase hk).1
  have z := sizes k
  obtain ⟨us,u,f,l,_⟩ := LeastUpper.fixedTransfer (t:=s+3) a.1 h.1 h.2.1 (by omega)
  have v : Play (s+3+us.length) vs := relax g.1 (by omega)
  have no : ¬ E (branch k) (up (B k)) := noSmall (by omega)
  have play := DecimalExchange.join u v (fun x i y j => avoid a.1 (f x i) (g.2.1 y j) no)
  refine ⟨us++vs,⟨play,List.forall_mem_append.mpr
    ⟨fun x m => inGame a (f x m),fun x m => inGame (base hk) (g.2.1 x m)⟩,
    List.forall_mem_append.mpr ⟨fun x m => ⟨_,f x m,ProfileTrees.law.refl _⟩,
      fun x m => ⟨_,g.2.1 x m,a.2.2⟩⟩⟩,by rw [List.length_append,l]⟩

def term (k : Nat) (T : Tree 1) : Trio := ![T,J k,J k]

theorem termFixed (hk : 6 ≤ k) (T) : Fixed k T (term k T) :=
  ⟨_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,JointWarm.mid hk,JointWarm.mid hk⟩

theorem longer (eq : k = leaves-1)
    (opt : Opt (Trio.initial+4) (Game k (Thin k)) xs) :
    ∃ ys, Play (Trio.initial+3) ys ∧ (∀ x ∈ ys, Game k (After k) x) ∧
      xs.length+1 < ys.length := by
  have hk : 6 ≤ k := by subst k; decide
  have tt : Trio.initial = 3*k+8 := by subst k; decide
  have z := sizes k
  obtain ⟨x,ts,vs,rfl,h,g⟩ := thinOpt eq opt
  obtain ⟨ys,⟨p,a,m⟩,l⟩ := rows hk ts vs (s:=Trio.initial+3) h g
  have block (T) (t : After k T) (n : ¬ E T (branch k)) (y) (i : y ∈ ys) :
      ¬ Match (term k T) y := by
    obtain ⟨U,f,e⟩ := m y i
    exact avoid t.1 (termFixed hk _) f (fun q => n (ProfileTrees.law.trans q e))
  have d : After k (double k) := above hk (base hk)
  obtain ⟨u,v⟩ := sideCase hk
  obtain ⟨w,r⟩ := edgeCase hk
  refine ⟨term k (double k)::term k (side k)::term k (edge k)::ys,?_,
    List.forall_mem_cons.mpr ⟨inGame d (termFixed hk _),
      List.forall_mem_cons.mpr ⟨inGame u (termFixed hk _),
        List.forall_mem_cons.mpr ⟨inGame w (termFixed hk _),a⟩⟩⟩,
    by simp only [List.length_cons,List.length_append]; omega⟩
  refine ⟨?_,?_,?_,?_,?_,block _ w (noSmall (by omega)),p⟩
  · rw [term,cost3,jSize]; omega
  · intro y i
    rcases List.mem_cons.mp i with rfl|i
    · exact avoid d.1 (termFixed hk _) (termFixed hk _) v
    rcases List.mem_cons.mp i with rfl|i
    · exact avoid d.1 (termFixed hk _) (termFixed hk _) r
    exact block _ d (leafCase hk).2 y i
  · rw [term,cost3,jSize]; omega
  · intro y i
    rcases List.mem_cons.mp i with rfl|i
    · exact avoid u.1 (termFixed hk _) (termFixed hk _) (separate k)
    exact block _ u (noSmall (by omega)) y i
  rw [term,cost3,jSize]; omega

#print axioms avoid
#print axioms inGame
#print axioms rows
#print axioms termFixed
#print axioms longer
end TreeThree.UpperSteps
end
