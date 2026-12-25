import TreeThree.DelayHigh
import TreeThree.AfterSpikeBox

/-! An encountered proper predecessor ends the guarded part of the replay. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project child align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize left right)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open MixPair (pack packSize)
open Inside (Rest Safe m0 m1 markerSizes)
open AfterSpikeCode (Input)
open TrioNext (Opt)
variable {n s t p q : Nat} {C T V W U X Y : Tree 1} {x y z : Trio} {xs : List Trio}

variable {A D : Tree 1} {pre tail ys : List Trio}

/-- The sequence has reached an arm below A, possibly A itself. -/
def Reach (n : Nat) (A : Tree 1) (x : Trio) :=
  ∃ D V, Both x (row (n+1) D V) ∧ Big (n+1) D ∧ Big (n+1) V ∧ E D A

def Proper (n : Nat) (A : Tree 1) (x : Trio) :=
  ∃ D V, Both x (row (n+1) D V) ∧ Big (n+1) D ∧ Big (n+1) V ∧ E D A ∧ D.n < A.n

def Stopped (n : Nat) (A : Tree 1) (x : Trio) :=
  ¬ High n A x ∧ ∀ W, Big (n+1) W → E (spike n) W → ¬ Match (row (n+1) A W) x

theorem entered (hn : 5 ≤ n) (a : Big (n+1) A) (v : Big (n+1) V)
    (m : Remaining n x) (e : Match x (row (n+1) A V)) : Reach n A x := by
  obtain ⟨_,_,g,t,w,_⟩ := (classify hn).mp m
  rcases PairStart.compare (by omega : 6 ≤ n+1) a v (TrioNext.law.trans g.2 e) with i|i
  · exact ⟨_,_,g,t,w,i.1⟩
  exact ⟨_,_,Inside.swap g,w,t,i.2⟩

theorem Reach.low (hn : 5 ≤ n) (a : Free n A) (r : Reach n A x) : ¬ High n A x := by
  obtain ⟨_,_,g,t,v,e⟩ := r
  rintro ⟨_,_,h,_,_,u,w⟩
  rcases PairStart.compare (by omega : 6 ≤ n+1) t v (TrioNext.law.trans h.2 g.1) with i|i
  · exact u.ban a (ProfileTrees.law.trans i.1 e)
  exact w.ban a (ProfileTrees.law.trans i.2 e)

theorem stoppedBelow (hn : 5 ≤ n) (a : Small n A) (e : E D A) (l : D.n < A.n)
    (m : Remaining n x) (h : ¬ High n D x) : Stopped n A x := by
  refine ⟨fun u => h (u.down e),fun W w b hit => h (High.map hn ?_ hit m)⟩
  exact ⟨A,W,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,a.1,w,.inr (.inr ⟨e,l⟩),.inl b⟩

theorem freeRow (hn : 5 ≤ n) (a : Small n A) (v : Big (n+1) V) :
    Remaining n (row (n+1) A V) := by
  exact ((openSlot hn).mpr ⟨V,A,Inside.swap ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,
    v,a.1,a.2.1⟩).1

structure Gate (n s : Nat) (A C : Tree 1) : Prop where
  hn : 5 ≤ n
  a : Small n A
  c : Big (n+1) C
  fit : A.n+C.n+(n+4) ≤ s

theorem Gate.blocked (b : Gate n s A C) (g : Both x (row (n+1) T V))
    (t : Big (n+1) T) (v : Big (n+1) V) (no : ¬ E (spike n) V)
    (f : E (spike n) T → ¬ E (m0 n) V)
    (avoid : ¬ Match (row (n+1) A C) x) (p : ¬ Proper n A x) (u : E (guard n C) T) :
    ¬ Reach n A x ∧ Stopped n A x := by
  have i : E (spike n) T := ProfileTrees.law.trans (left _ _) u
  have c : E C T := ProfileTrees.law.trans (right _ _) u
  have bad : ¬ E A V := fun e => avoid (TrioNext.law.trans
    (MixOrder.either (ProfileTrees.law.refl _) (.inr ⟨e,c⟩)) g.2)
  have nv : ¬ E V A := by
    intro e
    have ne : ¬ V.n < A.n := fun l => p ⟨_,_,Inside.swap g,v,t,e,l⟩
    have := ProfileTrees.mono e
    exact bad (TrioNext.reverse e (by omega))
  have nt : ¬ E T A := fun e => b.a.2.1.1 (ProfileTrees.law.trans i e)
  have hn := b.hn
  have small : ¬ Over n A V := fun r => r.elim no (fun r => r.elim (f i) (fun r => bad r.1))
  refine ⟨?_,?_,?_⟩
  · rintro ⟨_,_,h,w,y,e⟩
    rcases PairStart.compare (by omega : 6 ≤ n+1) w y (TrioNext.law.trans g.2 h.1) with z|z
    · exact nt (ProfileTrees.law.trans z.1 e)
    exact nv (ProfileTrees.law.trans z.2 e)
  · rintro ⟨_,_,h,_,_,l,r⟩
    rcases PairStart.compare (by omega : 6 ≤ n+1) t v (TrioNext.law.trans h.2 g.1) with z|z
    · exact small (r.map z.2)
    exact small (l.map z.1)
  intro W _ w e
  rcases PairStart.compare (by omega : 6 ≤ n+1) t v (TrioNext.law.trans e g.1) with z|z
  · exact no (ProfileTrees.law.trans w z.2)
  exact bad z.1

#print axioms entered
#print axioms Reach.low
#print axioms stoppedBelow
#print axioms freeRow
#print axioms Gate.blocked
end TreeThree.AfterSpike
end
