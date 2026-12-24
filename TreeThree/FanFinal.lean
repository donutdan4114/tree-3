import TreeThree.FanCompile
import TreeThree.FanWrite
import TreeThree.FanReflect
import TreeThree.FanBound
import TreeThree.FanFactor

/-! Close both inductions and specialize the exact cuts to the pair game. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open NativeComb (Mono leaf ident compose leafAt push)
open NativeBranches (graft real Enters constructorLaw)
open NativeAddresses (present)
open CompilerMarkers (marker pair pairKids enterChild embSize)
open MarkerRank (stem unary)
open BinSaturation (packed)
variable {n m d j k h : Nat} {S T U V : Mono} {f : Fin m → Mono}

open StarWarm (leaves)
variable {s r : Nat}

theorem stateSound {p : Fin m → Mono} (w : State d j h p) :
    ∃ F, Sound d j h (graft 0 p) w.Z F := by
  classical
  let F (X : Mono) := if a : Domain d (graft 0 p) X then (w.write X a).choose else leaf
  have spec (X : Mono) (a : Domain d (graft 0 p) X) : Written w X (F X) := by
    unfold F
    rw [dif_pos a]
    exact (w.write X a).choose_spec
  refine ⟨F,?_,fun X Y a b e => (spec X a).reflect (spec Y b) e⟩
  intro X a
  have q := (spec X a).info
  exact ⟨q.low,compose w.da (compose w.ab (compose w.bc q.hit)),q.branch,q.cost,q.avoid⟩

theorem code (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d) : Compilation d j :=
  compile hd hj le stateSound

theorem pay (hd : 7 ≤ d) (j s : Nat) (hj : 2 ≤ j) (le : j ≤ d)
    (large : 1000*d ≤ s) : Affordable s (classAt d j) (below d j) :=
  affordable hd hj le large (bound hd hj le large (code hd hj le))

theorem exactSingle (hd : 7 ≤ d) (large : 1000*d ≤ s) :
    peak s (MarkedCut.mid (d-1)) = blocks d d s :=
  single hd large (pay hd)

theorem exactPair (eq : n+1 = leaves-1) (lo : 2 ≤ r) :
    ∃ p, Trio.Maximum (MiddleSingle.Large (n+1)) (3*(n+4)+r) p ∧
      1000*(n+2) ≤ n+4+r+p ∧
      FivePair.pairs r = p + blocks (n+2) (n+2) (n+4+r+p) :=
  pairLevels eq lo (pay (by unfold leaves at eq; omega))

theorem exactRest (eq : n+1 = leaves-1) :
    ∃ g, Trio.Maximum (Inside.Rest n) (3*(n+4)+3) g ∧
      1000*(n+2) ≤ n+4+3+g ∧
      FivePair.pairs 2 = 1+g + blocks (n+2) (n+2) (n+4+3+g) :=
  restLevels eq (pay (by unfold leaves at eq; omega))

#print axioms stateSound
#print axioms code
#print axioms pay
#print axioms exactSingle
#print axioms exactPair
#print axioms exactRest
end TreeThree.FanCut
end
