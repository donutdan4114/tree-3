import TreeThree.SixList
import TreeThree.WordObstruction
import TreeThree.SecondShadow

/-! The finite comparison table needed for three fixed omission tests.
Rows A, E, X, Y, Z index input arms. Columns E, X, Y, Z, U(Y)
index the arms that appear in a question. -/
noncomputable section
namespace TreeThree.SixTests
open TreeResearch
open ProfileTrees (E)
open StarWarm (A B X J more fitsA)
open RayShape (bush bushSize up upSize upIn tip tipSize project)
open QuadPhase (Trio Match cost)
open StarWarm (leaves)
open TrioMore (Three)
open TrioNext (Opt)
variable {k : Nat}

def arm (k : Nat) : Fin 6 → Tree 1 :=
  ![A k,B k,X k,J k,bush (k+3),up (J k)]

def hit (i j : Fin 5) : Bool :=
  ![![true,true,true,true,true],![true,false,false,true,false],
    ![false,true,false,false,true],![false,false,true,false,true],
    ![false,false,false,true,false]] i j

private theorem xz (k : Nat) : ¬ E (X k) (bush (k+3)) := by
  intro h
  rcases project h with ⟨p,_,s⟩|⟨j,e⟩
  · have a : (A k).n ≤ tip.n := ProfileTrees.mono (s 0)
    rw [A,bushSize,tipSize] at a
    omega
  have a : (X k).n ≤ tip.n := ProfileTrees.mono e
  rw [X,A,upSize,bushSize,tipSize] at a
  omega

theorem compare (hk : 6 ≤ k) (i j : Fin 5) :
    E (arm k i.castSucc) (arm k j.succ) ↔ hit i j = true := by
  have x := MixedWarm.kitX hk
  have y := MixedWarm.kitY hk
  have ay := x.nh
  have az : E (A k) (bush (k+3)) := more (by omega)
  have bz : E (B k) (bush (k+3)) := more (by omega)
  have xy : E (X k) (up (J k)) := RayShape.extend ay
  have byy : ¬ E (B k) (up (J k)) :=
    fun e => x.bn (SecondLift.branchDive (by omega : 2 ≤ k+2) e)
  have yb : ¬ E (J k) (B k) := fun e => x.bn (TrioNext.reverse e
    (by rw [x.ns,B,bushSize]; omega))
  have yz : ¬ E (J k) (bush (k+3)) :=
    WordObstruction.starMiss (by omega : 3 ≤ k+1) _
  have zb : ¬ E (bush (k+3)) (B k) := StarWarm.smallNo (by rw [B,bushSize]; omega)
  have zx : ¬ E (bush (k+3)) (X k) := fun h => x.bm (ProfileTrees.law.trans bz h)
  have zy : ¬ E (bush (k+3)) (J k) := fun h => x.bn (ProfileTrees.law.trans bz h)
  have zyy : ¬ E (bush (k+3)) (up (J k)) := fun h => byy (ProfileTrees.law.trans bz h)
  have cases : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  rcases cases i with rfl|rfl|rfl|rfl|rfl <;>
    rcases cases j with rfl|rfl|rfl|rfl|rfl
  · exact iff_of_true (fitsA k) rfl
  · exact iff_of_true x.mh rfl
  · exact iff_of_true ay rfl
  · exact iff_of_true az rfl
  · exact iff_of_true (ProfileTrees.law.trans ay (upIn _)) rfl
  · exact iff_of_true (ProfileTrees.law.refl _) rfl
  · exact iff_of_false x.bm (by decide)
  · exact iff_of_false x.bn (by decide)
  · exact iff_of_true bz rfl
  · exact iff_of_false byy (by decide)
  · exact iff_of_false (StarWarm.notXA k) (by decide)
  · exact iff_of_true (ProfileTrees.law.refl _) rfl
  · exact iff_of_false x.mn (by decide)
  · exact iff_of_false (xz k) (by decide)
  · exact iff_of_true xy rfl
  · exact iff_of_false yb (by decide)
  · exact iff_of_false y.mn (by decide)
  · exact iff_of_true (ProfileTrees.law.refl _) rfl
  · exact iff_of_false yz (by decide)
  · exact iff_of_true (upIn _) rfl
  · exact iff_of_false zb (by decide)
  · exact iff_of_false zx (by decide)
  · exact iff_of_false zy (by decide)
  · exact iff_of_true (ProfileTrees.law.refl _) rfl
  · exact iff_of_false zyy (by decide)

#print axioms compare
end TreeThree.SixTests
end
