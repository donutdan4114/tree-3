import TreeThree.InsideNext

/-! A guard above the two forbidden components protects a ternary packet. -/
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
open MiddleSingle (Large)
open StrictSeeds (spike form)
open MixPair (pack packSize)
open Inside (Rest)
open TrioNext (Opt)
variable {n s : Nat} {A C T V W U X Y : Tree 1} {x y z : Trio} {xs : List Trio}

def Mark (n : Nat) (A T : Tree 1) := E (spike n) T ∨ E A T

def Warm (n : Nat) (A : Tree 1) (x : Trio) :=
  ∃ T V, Both x (row (n+1) T V) ∧ Mark n A T ∧ Mark n A V ∧ ¬ E T A ∧ ¬ E V A

def guard (n : Nat) (C : Tree 1) := fork (spike n) C
def box (n : Nat) (C T V : Tree 1) := pack (guard n C) T V

theorem spikeBig (hn : 5 ≤ n) : Big (n+1) (spike n) := StrictSeeds.valid hn 0

theorem spikeSize (n) : (spike n).n = n+5 := StrictSeeds.size n 0

theorem spikeBox (n C T V) : E (spike n) (box n C T V) :=
  ProfileTrees.law.trans (left _ _) (child ![guard n C,T,V] 0)

theorem boxSize (n C T V) : (box n C T V).n = 1+(1+(n+5)+C.n)+T.n+V.n := by
  rw [box,packSize,guard,forkSize,spikeSize]

theorem boxBig (hn : 5 ≤ n) (c : Big (n+1) C) (t : Big (n+1) T) (v : Big (n+1) V) :
    Big (n+1) (box n C T V) :=
  ⟨MiddlePacket.packMid (by omega)
    (MiddlePacket.forkMid (by omega) (spikeBig hn).1 c.1.2) t.1.2 v.1.2,
    by rw [boxSize]; omega⟩

def Quiet (n : Nat) (A T V : Tree 1) :=
  ¬ E T A ∧ ¬ E V A ∧ (¬ Mark n A T ∨ ¬ Mark n A V)

theorem stopBox (q : Quiet n A T V) (hn : 5 ≤ n)
    (t : Big (n+1) T) (v : Big (n+1) V) :
    ¬ Match (row (n+1) A (box n C X Y)) (row (n+1) T V) := by
  intro e
  have p := spikeBox n C X Y
  rcases PairStart.compare (by omega) t v e with a|a
  · exact q.2.2.elim (fun u => u (.inr a.1)) (fun u => u (.inl (ProfileTrees.law.trans p a.2)))
  exact q.2.2.elim (fun u => u (.inl (ProfileTrees.law.trans p a.2))) (fun u => u (.inr a.1))

theorem Mark.upward (q : Mark n A T) (e : E T V) : Mark n A V :=
  q.imp (fun a => ProfileTrees.law.trans a e) (fun a => ProfileTrees.law.trans a e)

theorem stopWarm (q : Quiet n A T V) (hn : 5 ≤ n) (w : Warm n A x)
    (t : Big (n+1) T) (v : Big (n+1) V) :
    ¬ Match x (row (n+1) T V) := by
  obtain ⟨X,Y,g,b,c,_⟩ := w
  intro e
  rcases PairStart.compare (by omega) t v (TrioNext.law.trans g.2 e) with a|a
  · exact q.2.2.elim (fun u => u (b.upward a.1)) (fun u => u (c.upward a.2))
  exact q.2.2.elim (fun u => u (c.upward a.2)) (fun u => u (b.upward a.1))

#print axioms spikeBig
#print axioms spikeSize
#print axioms spikeBox
#print axioms boxSize
#print axioms boxBig
#print axioms stopBox
#print axioms Mark.upward
#print axioms stopWarm
end TreeThree.AfterSpike
end
