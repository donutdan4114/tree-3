import TreeThree.NestRun
import TreeThree.NestLetters

/-! Six vertices per copy of the top marker. Every subsequent phase can reset both depth and dimension. -/
noncomputable section
namespace TreeThree.NestRun
open TreeResearch
open ProfileTrees (E)
open GuardTriple (gain)
open GoucherRuns (weak weakGrow)
open VectorTag (mass hits)
open VectorRun (Allowed Run countdown)
open RayShape (node tip)
open MarkerGrowth (iterate)
open NestGrowth (vec H phi grow rise)
variable {A Q V : Tree 1} {m k i d t z : Nat} {f : Fin m → Tree 1}
  {xs ws : List (Tree 1)} {R : Nat → Tree 1} {C : Nat → Nat → Tree 1}

open VectorGrowth (seed)
open QuadPhase (Trio Play)
open TrioMore (triple)

theorem seedBig : 32 ≤ seed := by
  have h : 32 ≤ GuardPrefix.index := by decide
  exact h.trans ((weakGrow _).le.trans ((Nat.le_add_right _ 5).trans VectorGrowth.seedTags))

theorem phase (a : E A (node f)) (eq : A.n = (node f).n)
    (big : 8 ≤ A.n) (size : Q.n = 6) (ok : Valid A Q R C)
    (hz : 32 ≤ z) (hi : i ≤ k) (fit : 3*A.n+6*k+11+weak z ≤ t) :
    Run A f t (phi z) (fun ws => hits Q ws = i) := by
  have good : Allowed A ([tip] ++ List.replicate i Q) := by
    refine ⟨List.append_ne_nil_of_left_ne_nil (by simp) _,?_⟩
    intro W m h
    have sub := ProfileTrees.mono h
    rcases List.mem_append.mp m with l|r
    · rw [List.mem_singleton.mp l,RayShape.tipSize] at sub
      omega
    rw [(List.mem_replicate.mp r).2] at sub
    omega
  have budget : mass ([tip] ++ List.replicate i Q) ≤ NestCost.room k z z := by
    simp only [VectorTag.mass_append,VectorTag.mass_replicate,size,NestCost.room,
      show mass [tip] = 1 by simp [mass]]
    omega
  apply (stages a eq ok k z hz le_rfl good budget fit).imp
  intro ws e
  have no : hits Q [tip] = 0 := by
    apply VectorTag.hits_zero
    intro W m h
    have sub := ProfileTrees.mono h
    rw [List.mem_singleton.mp m,RayShape.tipSize] at sub
    omega
  rw [e.absent ok,VectorTag.hits_append,no,VectorTag.hits_self,zero_add]

theorem launch (a : E A (node f)) (eq : A.n = (node f).n)
    (big : 8 ≤ A.n) (hk : 1 ≤ k) (fit : 3*A.n+40+6*k ≤ t) :
    Run A f t (iterate phi k seed) (fun _ => True) := by
  obtain ⟨Q,R,C,size,ok⟩ := NestLetters.alphabet big
  have valid : Valid A Q R C := ok
  have good : Allowed A (List.replicate k Q) :=
    ⟨fun e => by have := (List.replicate_eq_nil_iff Q).mp e; omega,by
        intro W m e
        have := ProfileTrees.mono e
        rw [(List.mem_replicate.mp m).2] at this
        omega⟩
  have first : Run A f t seed (fun ws => hits Q ws = k) :=
    VectorRun.row (z:=10) eq good (VectorTag.hits_self Q k) (by decide)
      (by rw [VectorTag.mass_replicate,size]; omega)
  have next (v : Nat) (hv : 3*A.n+6*k+11+weak seed ≤ v) :
      Run A f v (iterate phi k seed) (fun ws => hits Q ws < k) := by
    have step (i) (hi : i < k) (u) (hu : seed ≤ u) (w) (hw : 3*A.n+6*k+11+weak u ≤ w) :
        Run A f w (phi u) (fun ws => True ∧ hits Q ws = 0+i) := by
      exact (phase a eq big size valid (seedBig.trans hu) hi.le hw).imp
        (fun _ h => ⟨trivial,h.trans (Nat.zero_add _).symm⟩)
    exact (VectorRun.countdown a eq rise hk hv step).imp
      (fun _ h => by simpa using h.2)
  exact (first.follow a eq (by omega : 3*A.n+6*k+11 ≤ t) next (B:=Q)
    (fun _ _ h m => by rw [h]; exact m)).imp (fun _ _ => trivial)

def phases := 140737488355321
def length := iterate gain (weak GuardPrefix.index) (iterate phi phases seed)
variable {s x : Nat}

theorem bound {us : List Trio} (ok : Play s us) (hx : 7 ≤ x) (hk : 1 ≤ k)
    (fit : 3*x+6+s ≤ t) (paid : 3*(x+1)+40+6*k ≤ t+us.length) :
    4*iterate gain (weak x) (iterate phi k seed)+6 ≤ triple t := by
  have large := VectorGrowth.seedLarge.trans (VectorGrowth.advance rise k seed)
  apply VectorPlay.insert ok (by omega) fit
  intro A full d f a eq
  exact launch a eq (by omega) hk (by omega)

theorem actual : 4*length+6 ≤ triple Trio.initial := by
  obtain ⟨us,ok,len⟩ := GuardPrefix.seed
  exact bound (x:=GuardPrefix.index) (k:=phases) ok (by decide) (by decide) (by decide)
    (by rw [List.length_cons,len,WeakExact.value]; decide)

#print axioms seedBig
#print axioms phase
#print axioms launch
#print axioms bound
#print axioms actual
end TreeThree.NestRun
end
