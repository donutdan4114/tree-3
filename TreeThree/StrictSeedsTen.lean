import TreeThree.StrictSeedsStart

/-! Exact recognition of the ten possible unordered pairs of covers. -/
noncomputable section
namespace TreeThree.StrictSeeds
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip up tipIn edge chain chainSize bush bushSize)
open StarWarm (B J leaves noSmall arms graft)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioNext (Opt)
open MixOrder (Both)
open MarkedCut (mid)
open MiddleCut (Pairs)
open MiddleSingle (Large)
open PairStart (Big row aa ff dd)
open OneSpare (two sons)
variable {k n s : Nat} {T V : Tree 1} {x : Trio} {xs : List Trio}

theorem lowerBound (hn : 5 ≤ n) {i j : Fin 4} (l : i < j) :
    ¬ E (form n i) (form n j) := by
  have h : 6 ≤ n+1 := by omega
  have disjoint {a b : Fin 4} (m : ¬ E (form n a) (form n b)) :
      ¬ E (form n b) (form n a) :=
    fun e => m (TrioNext.reverse e (by rw [size,size]))
  have desc : ¬ E (form n 1) (form n 0) :=
    OneSpare.noUnary hn (by simp)
  have spikeA : ¬ E (form n 0) (form n 2) :=
    OneSpare.noTwo (by simp) (StarWarm.smallNo (by simp; omega))
  have spikeF : ¬ E (form n 0) (form n 3) :=
    OneSpare.noTwo (by simp) (StarWarm.smallNo (by simp; omega))
  obtain ⟨af,ad,fd,_⟩ := PairStart.avoid h
  have cases : ∀ a b : Fin 4, a < b →
      (a=0 ∧ b=1) ∨ (a=0 ∧ b=2) ∨ (a=0 ∧ b=3) ∨ (a=1 ∧ b=2) ∨
      (a=1 ∧ b=3) ∨ (a=2 ∧ b=3) := by decide
  rcases cases i j l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact disjoint desc
  · exact spikeA
  · exact spikeF
  · exact disjoint (a:=2) (b:=1) ad
  · exact disjoint (a:=3) (b:=1) fd
  exact af

theorem distinct (hn : 5 ≤ n) {i j : Fin 4} (a : E (form n i) (form n j)) : i=j := by
  rcases lt_trichotomy i j with l|l|l
  · exact (lowerBound hn l a).elim
  · exact l
  exact (lowerBound hn l (TrioNext.reverse a (by rw [size,size]))).elim

theorem unique (hn : 5 ≤ n) {i j a b : Fin 4} (l : i ≤ j) (r : a ≤ b)
    (m : Match (pair n i j) (pair n a b)) : i=a ∧ j=b := by
  rcases PairStart.compare (by omega : 6 ≤ n+1) (valid hn a) (valid hn b)
    (C:=form n i) (D:=form n j) m with ⟨p,q⟩|⟨p,q⟩
  · exact ⟨distinct hn p,distinct hn q⟩
  have := distinct hn p
  have := distinct hn q
  omega

theorem legal (hn : 5 ≤ n) (i j : Fin 4) :
    Large (n+1) (pair n i j) ∧ cost (pair n i j) = 3*(n+1+3)+2 := by
  refine ⟨PairStart.ok (by omega) (valid hn i) (valid hn j),?_⟩
  rw [pair,row,cost3,bSize,size,size]
  omega

theorem count : Fintype.card {p : Fin 4 × Fin 4 // p.1 ≤ p.2} = 10 := by decide

theorem occurs (hn : 5 ≤ n) (opt : Opt (3*(n+1+3)+2) (Pairs (n+1)) xs)
    (i j : Fin 4) : ∃ x ∈ xs, Both x (pair n i j) := by
  obtain ⟨a,s⟩ := legal hn i j
  obtain ⟨x,h,m,w⟩ := opt.maxed.initial TrioNext.law a.1 s.le
  exact ⟨x,h,w,m⟩

#print axioms lowerBound
#print axioms distinct
#print axioms unique
#print axioms legal
#print axioms count
#print axioms occurs
end TreeThree.StrictSeeds
end
