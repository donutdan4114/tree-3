import TreeThree.StrictSeedsTen
import TreeThree.TagPeakLayer

/-! One test for the double elongation in both components. -/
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

def threeSons (n : Nat) : Fin (n+3) → Tree 1 :=
  Fin.cons (chain 1) (sons n (chain 1))

def triple (n : Nat) := node (threeSons n)

theorem tripleSize (n) : (triple n).n = n+2+5 := by
  simp [triple,threeSons,sons,arms,RayShape.total,Fin.sum_univ_succ]
  omega

theorem childSize (n) (i : Fin (n+3)) : (threeSons n i).n ≤ 2 := by
  cases i using Fin.cases with
  | zero => exact (chainSize 1).le
  | succ i =>
    cases i using Fin.cases with
    | zero => exact (chainSize 1).le
    | succ i =>
      cases i using Fin.cases with
      | zero => exact (chainSize 1).le
      | succ _ => exact RayShape.tipSize.le.trans (by decide)

theorem extendsSpike (n) : E (spike (n+1)) (triple n) := by
  apply align id Function.injective_id
  intro i
  cases i using Fin.cases with
  | zero => exact ProfileTrees.law.refl _
  | succ i =>
    cases i using Fin.cases with
    | zero => exact ProfileTrees.law.refl _
    | succ _ => exact tipIn _

theorem tripleBig (hn : 4 ≤ n) : Big (n+2) (triple n) := by
  refine ⟨⟨ProfileTrees.law.trans (valid (by omega : 5 ≤ n+1) 0).1.1
    (extendsSpike n),?_⟩,by rw [tripleSize]; omega⟩
  intro e
  rcases project e with ⟨p,inj,_⟩|⟨j,h⟩
  · have : n+4 ≤ n+3 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  have le : (B (n+2)).n ≤ 2 := (ProfileTrees.mono h).trans (childSize n j)
  rw [bSize] at le
  omega

theorem childHit {d : Nat} {f : Fin (d+1) → Tree 1} (e : E (node f) (triple n)) :
    (f 0).n ≤ 2 := by
  rcases project e with ⟨p,_,m⟩|⟨j,h⟩
  · exact (ProfileTrees.mono (m 0)).trans (childSize n _)
  exact (RayShape.smaller f 0).le.trans ((ProfileTrees.mono h).trans (childSize n j))

theorem onlySpike {i : Fin 4} (e : E (form (n+1) i) (triple n)) : i = 0 := by
  rcases (by decide : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3) i with rfl|rfl|rfl|rfl
  · rfl
  · have m : (J (n+2)).n ≤ 2 := childHit (f:=fun _ : Fin 1 => J (n+2)) e
    rw [jSize] at m
    omega
  · have m : (chain 2).n ≤ 2 := childHit (f:=arms (n+2) (chain 2)) e
    rw [chainSize] at m
    omega
  have m : (bush 2).n ≤ 2 := childHit (f:=arms (n+2) (bush 2)) e
  rw [bushSize] at m
  omega

def probe (n : Nat) := row (n+2) (spike (n+1)) (triple n)

theorem recognize (eq : n+2 = leaves-1)
    (opt : Opt (3*(n+2+3)+2) (Pairs (n+2)) (x::xs)) :
    Both x (pair (n+1) 0 0) ↔ ¬ Profile.Present Match (x::xs) (probe n) := by
  have hn : 4 ≤ n := by unfold leaves at eq; omega
  have hk : 5 ≤ n+1 := by omega
  have h := valid hk 0
  have v := tripleBig hn
  have s : cost (probe n) = 3*(n+2+3)+3 := by
    change cost (row (n+2) (form (n+1) 0) (triple n)) = _
    rw [row,cost3,bSize,size,tripleSize]
    omega
  have allowed : Pairs (n+2) (probe n) := (PairStart.ok (by omega) h v).1
  rw [←TagPeak.first opt allowed s]
  constructor
  · intro a
    exact TrioNext.law.trans a.1 (MixOrder.vec (ProfileTrees.law.refl _)
      (ProfileTrees.law.refl _) (extendsSpike n))
  intro must
  obtain ⟨z,zs,i,j,l,_,a⟩ := opening eq opt
  obtain ⟨rfl,rfl⟩ := List.cons.inj l
  have u := PairStart.compare (by omega : 6 ≤ n+2) h v
    (C:=form (n+1) i) (D:=form (n+1) j) (TrioNext.law.trans a.2 must)
  rcases u with ⟨u,w⟩|⟨u,w⟩
  · rwa [distinct hk u,onlySpike w] at a
  rwa [onlySpike u,distinct hk w] at a

#print axioms tripleSize
#print axioms childSize
#print axioms extendsSpike
#print axioms tripleBig
#print axioms childHit
#print axioms onlySpike
#print axioms recognize
end TreeThree.StrictSeeds
end
