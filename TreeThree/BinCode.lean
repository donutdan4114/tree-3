import TREEn

/-!
Binary replacement trees for the noncomb exchange. A marker p serves
both as a depth test and as a multiplicity test. The target payload
alone is required to avoid the marker in each comparison.
-/
namespace TreeThree.BinCode
open NativeBranches NativeComb CompilerMarkers MarkerRank

def R (p X : Mono) := stem 2 (pair p X)
def H (p L : Mono) := pair (pair p p) L
def P (p C : Mono) := pair (stem 4 p) C

theorem sizeR (p X : Mono) :
    (R p X).nodes.length = 3+p.nodes.length+X.nodes.length := by
  rw [R,stemSize,sizePair]; omega

theorem sizeH (p X : Mono) :
    (H p X).nodes.length = 2+2*p.nodes.length+X.nodes.length := by
  rw [H,sizePair,sizePair]; omega

theorem sizeP (p X : Mono) :
    (P p X).nodes.length = 5+p.nodes.length+X.nodes.length := by
  rw [P,sizePair,stemSize]; omega

theorem left (a b : Mono) : Enters a (pair a b) :=
  enterChild a (pairKids a b) 0 (ident a)

theorem inR (p X : Mono) : Enters p (R p X) :=
  compose (left p X) (intoStem ..)

theorem inH (p X : Mono) : Enters p (H p X) :=
  compose (left p p) (left _ X)

theorem inP (p X : Mono) : Enters p (P p X) :=
  compose (intoStem 4 p) (left _ X)

/-- The child of a unary source enters a single target arm whether
the root matches or dives. -/
private theorem unaryPair {a b c : Mono} (e : Enters (unary a) (pair b c)) :
    Enters a b ∨ Enters a c := by
  have found : ∃ i : Fin 2, Enters a (pairKids b c i) := by
    rw [unary,pair,constructorLaw] at e
    rcases e with ⟨_,f,_,arms⟩|⟨j,dive⟩
    · exact ⟨f 0,arms 0⟩
    · exact ⟨j,compose (intoStem 1 a) dive⟩
  obtain ⟨i,hi⟩ := found
  unfold pairKids at hi
  split at hi
  · exact Or.inl hi
  · exact Or.inr hi

private theorem tooBig (a b : Mono) : ¬Enters (pair a b) a := by
  intro e
  have cap := embSize e
  rw [sizePair] at cap
  omega

private theorem reflectPair {a X Y : Mono} (avoid : ¬Enters a Y)
    (e : Enters (pair a X) (pair a Y)) : Enters X Y := by
  rcases (pairLaw ..).mp e with ⟨_,ok⟩|⟨bad,_⟩|bad|bad
  · exact ok
  · exact (avoid bad).elim
  · exact (tooBig _ _ bad).elim
  · exact (avoid (compose (left a X) bad)).elim

private theorem block {a X b Y : Mono} (first : ¬Enters a b) (second : ¬Enters a Y) :
    ¬Enters (pair a X) (pair b Y) := by
  intro e
  rcases (pairLaw ..).mp e with ⟨bad,_⟩|⟨bad,_⟩|bad|bad
  · exact first bad
  · exact second bad
  · exact first (compose (left a X) bad)
  · exact second (compose (left a X) bad)

theorem rr {p X Y : Mono} (avoid : ¬ Enters p Y) (e : Enters (R p X) (R p Y)) :
    Enters X Y :=
  reflectPair avoid (BinaryFunding.peel 2 p X (pair p Y)
    (compose (intoStem 2 (pair p X)) e))

theorem hh {p X Y : Mono} (avoid : ¬ Enters p Y) (e : Enters (H p X) (H p Y)) :
    Enters X Y :=
  reflectPair (fun h => avoid (compose (left p p) h)) e

theorem pp {p X Y : Mono} (avoid : ¬ Enters p Y) (e : Enters (P p X) (P p Y)) :
    Enters X Y :=
  reflectPair (fun h => avoid (compose (intoStem 4 p) h)) e

theorem notHR {p X Y : Mono} (avoid : ¬ Enters p Y) : ¬ Enters (H p X) (R p Y) := by
  intro e
  exact block (tooBig p p) (fun h => avoid (compose (left p p) h))
    (BinaryFunding.peel 2 (pair p p) X (pair p Y) e)

theorem notRH {p X Y : Mono} (avoid : ¬ Enters p Y) : ¬ Enters (R p X) (H p Y) := by
  intro e
  change Enters (unary (unary (pair p X))) (pair (pair p p) Y) at e
  rcases unaryPair e with hit|miss
  · exact (unaryPair hit).elim (tooBig p X) (tooBig p X)
  · exact avoid (compose (left p X) (compose (intoStem 1 (pair p X)) miss))

private theorem stemLong (p : Mono) {n : Nat} (pos : 0 < n) :
    ¬Enters (stem n p) p := by
  intro e
  have cap := embSize e
  rw [stemSize] at cap
  omega

theorem notPR {p X Y : Mono} (avoid : ¬ Enters p Y) : ¬ Enters (P p X) (R p Y) := by
  intro e
  exact block (stemLong p (by decide : 0 < 4)) (fun h => avoid (compose (intoStem 4 p) h))
    (BinaryFunding.peel 2 (stem 4 p) X (pair p Y) e)

theorem notPH {p X Y : Mono} (avoid : ¬ Enters p Y) : ¬ Enters (P p X) (H p Y) := by
  apply block _ (fun h => avoid (compose (intoStem 4 p) h))
  intro e
  change Enters (unary (stem 3 p)) (pair p p) at e
  have short := stemLong p (by decide : 0 < 3)
  exact (unaryPair e).elim short short

#print axioms rr
#print axioms hh
#print axioms pp
#print axioms notHR
#print axioms notRH
#print axioms notPR
#print axioms notPH
end TreeThree.BinCode
