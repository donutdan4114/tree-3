import TreeThree.FanTestsRoot

/-! Three high families, with one finite packed test for each. -/
namespace TreeThree.FanCut
open NativeComb (Mono leaf compose ident)
open NativeBranches (graft Enters forcedDive)
open CompilerMarkers (pair pairKids pairLaw sizePair enterChild embSize)
open OuterReserveSaturation (Dom)
open BinSaturation (pattern packed shrink)
variable {d j : Nat}

def above (d j a b c : Nat) := pattern a b c (D d j)
def inside (d j a b c : Nat) := crown d j (pattern a b c leaf)
def beside (d j a b c : Nat) := pair (D d j) (pattern a b c leaf)

theorem familyAbove (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d) :
    Family d j (above d j) where
  size a b c := by
    rw [above,patternCost,D]
    have := testCrownSize hd j edge
    have z : edge.nodes.length = 2 := rfl
    omega
  reflect := patternReflect
  contains a b c := by
    obtain ⟨⟨m,q⟩,_⟩ := dLevel hd hj le
    exact ⟨⟨fun e => m (testPast (by omega) e),
            fun t e => q t (testPast (by omega) e)⟩,underPattern ..⟩

theorem familyInside (hd : 7 ≤ d) (hj : 2 ≤ j) (_le : j ≤ d) :
    Family d j (inside d j) where
  size a b c := by
    refine (testCrownSize hd j _).trans ?_
    rw [patternCost]
    have : leaf.nodes.length = 1 := rfl
    omega
  reflect := testRootReflect hd
  contains := testRootLevel hd hj

private theorem pastSide {n a b c : Nat} {f : Fin n → Mono} {T : Mono}
    (hn : 2 < n) (e : Enters (graft 0 f) (pair T (pattern a b c leaf))) :
    Enters (graft 0 f) T := by
  obtain ⟨i,h⟩ := forcedDive _ _ f (pairKids T (pattern a b c leaf)) hn e
  unfold pairKids at h
  split at h
  · exact h
  · exact (testLeaf hn h).elim

private theorem inSide (d j a b c : Nat) : Enters (D d j) (beside d j a b c) :=
  enterChild _ (pairKids (D d j) (pattern a b c leaf)) 0 (ident _)

theorem familyBeside (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d) :
    Family d j (beside d j) where
  size a b c := by
    rw [beside,sizePair,patternCost,D]
    have := testCrownSize hd j edge
    have z : edge.nodes.length = 2 := rfl
    have w : leaf.nodes.length = 1 := rfl
    omega
  reflect {a b c x y z} e := by
    rcases (pairLaw ..).mp e with ⟨_,sub⟩|⟨bad,_⟩|small|dive
    · exact patternReflect sub
    · exact (testLeaf (by omega) bad).elim
    · have := embSize small
      rw [sizePair] at this
      omega
    · exact (testLeaf (by omega) (compose (inSide d j a b c) dive)).elim
  contains a b c := by
    obtain ⟨⟨m,q⟩,_⟩ := dLevel hd hj le
    exact ⟨⟨fun e => m (pastSide (by omega) e),
            fun t e => q t (pastSide (by omega) e)⟩,inSide ..⟩

theorem domAbove (d j v a b c : Nat) :
    Dom v (above d j a b c) (packed (3*v+2) (D d j)) :=
  shrink v a b c (D d j)

theorem domInside (d j v a b c : Nat) :
    Dom v (inside d j a b c) (crown d j (packed (3*v+2) leaf)) := by
  apply BinSaturation.same
  intro i
  unfold arms
  split
  · exact shrink v a b c leaf
  · exact BinSaturation.self v _

theorem domBeside (d j v a b c : Nat) :
    Dom v (beside d j a b c) (pair (D d j) (packed (3*v+2) leaf)) := by
  apply BinSaturation.same
  intro i
  unfold pairKids
  split
  · exact BinSaturation.self v _
  · exact shrink v a b c leaf

#print axioms familyAbove
#print axioms familyInside
#print axioms familyBeside
#print axioms domAbove
#print axioms domInside
#print axioms domBeside
end TreeThree.FanCut
