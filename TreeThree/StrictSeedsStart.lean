import TreeThree.StrictSeeds
import TreeThree.PairStartSplit

/-! The possible first pairs at the first input to FivePair.step. -/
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

def form (n : Nat) : Fin 4 → Tree 1 :=
  ![spike n,dd (n+1),aa (n+1),ff (n+1)]

theorem size (n) (i : Fin 4) : (form n i).n = n+1+4 := by
  obtain ⟨a,f,d⟩ := PairStart.small (n+1)
  rcases (by decide : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3) i with rfl|rfl|rfl|rfl
  · change (two n (chain 1)).n = _
    rw [OneSpare.twoSize,chainSize]
  · exact d
  · exact a
  exact f

theorem valid (hn : 5 ≤ n) (i : Fin 4) : Big (n+1) (form n i) := by
  obtain ⟨a,f,d⟩ := PairStart.first (k:=n+1) (by omega)
  rcases (by decide : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3) i with rfl|rfl|rfl|rfl
  · exact ⟨OneSpare.twoMid hn (by simp) (by simp),by rw [size]; omega⟩
  · exact d
  · exact a
  exact f

theorem below (h : Big (n+1) T) : ∃ i, E (form n i) T := by
  rcases oneOf h with e|e|e|e
  · exact ⟨1,e⟩
  · exact ⟨0,e⟩
  · exact ⟨2,e⟩
  exact ⟨3,e⟩

theorem cover (h : Big (n+1) T) (s : T.n ≤ n+1+4) :
    ∃ i, E (form n i) T ∧ E T (form n i) := by
  obtain ⟨i,m⟩ := below h
  exact ⟨i,m,TrioNext.reverse m (by rw [size]; have := h.2; omega)⟩

def pair (n : Nat) (i j : Fin 4) := row (n+1) (form n i) (form n j)

theorem sorted (a : Large (n+1) x) (s : cost x ≤ 3*(n+1+3)+2) :
    ∃ i j, i ≤ j ∧ Both x (pair n i j) := by
  obtain ⟨T,V,g,t,v,_⟩ := a.1.orient
  obtain ⟨l,r⟩ := (MiddleSingle.tall g).mp a.2
  rw [g.price,bSize] at s
  obtain ⟨i,m,m'⟩ := cover ⟨t,l⟩ (by omega)
  obtain ⟨j,q,q'⟩ := cover ⟨v,r⟩ (by omega)
  rcases le_total i j with h|h
  · exact ⟨i,j,h,TrioNext.law.trans g.1 (MixOrder.vec (ProfileTrees.law.refl _) m' q'),
      TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) m q) g.2⟩
  exact ⟨j,i,h,TrioNext.law.trans g.1
    (MixOrder.either (ProfileTrees.law.refl _) (.inr ⟨m',q'⟩)),
    TrioNext.law.trans (MixOrder.either (ProfileTrees.law.refl _) (.inr ⟨q,m⟩)) g.2⟩

theorem opening (eq : n+1 = leaves-1)
    (opt : Opt (3*(n+1+3)+2) (Pairs (n+1)) xs) :
    ∃ x tail i j, xs = x::tail ∧ i ≤ j ∧ Both x (pair n i j) := by
  obtain ⟨pre,tail,rfl,p,_⟩ := PairStart.split eq le_rfl opt
  cases pre with
  | nil =>
    obtain ⟨a,h,len,z⟩ := PairStart.run eq
    have := p.2.2 a h z
    rw [List.length_nil] at this
    have : 6 ≤ n+1 := by unfold leaves at eq; omega
    omega
  | cons x ys =>
    obtain ⟨i,j,l,m⟩ := sorted (p.2.1 x (.head _)) p.1.1
    exact ⟨_,ys++tail,i,j,rfl,l,m⟩

#print axioms size
#print axioms valid
#print axioms below
#print axioms cover
#print axioms sorted
#print axioms opening
end TreeThree.StrictSeeds
end
