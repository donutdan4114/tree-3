import TreeThree.SecondDouble

/-! For a proposed opening with unequal active arm sizes, we can add
one vertex to each of two arms. Only the new largest arm can receive an
oversized blocker. The other arm has two possible extensions. -/
noncomputable section
namespace TreeThree.SecondProbe
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
open TrioMore (Pair Three pair triple)
open Profile (Ready Present Maxed)
open TagPeak (Lift)
open scoped Classical
variable {x y z w : Trio} {xs ys : List Trio} {t s b : Nat} {P : Trio → Prop}
variable {i j k : Fin 3} {A B : Tree 1}
open Second (Top)
open SecondRay (Step)
open SecondLift (liftAt critical hit countMono)
open RayShape (up node split)

def mixed (z : Trio) (i j : Fin 3) (U V : Tree 1) := put (put z j V) i U

def Good (P : Trio → Prop) (z a : Trio) :=
  P a ∧ Match z a ∧ cost a = cost z + 2

theorem mixedGood (r : Rule P b) (pz : P z) (small : 3 ≤ (z j).n)
    (lt : (z j).n < (z i).n) (u : Step (z i) A) (v : Step (z j) B) :
    Good P z (mixed z i j A B) := by
  have ne : i ≠ j := by rintro rfl; omega
  have f := liftAt r pz small v.2 v.1
  have e : put z j B i = z i := by simp [put,ne]
  have g := liftAt (i:=i) (B:=A) r f.1 (by rw [e]; omega)
    (by rw [e]; exact u.2) (by rw [e]; exact u.1)
  exact ⟨g.1,law.trans f.2.1 g.2.1,g.2.2.trans (congrArg (·+1) f.2.2)⟩

theorem decrease (z : Trio) (i : Fin 3) (miss : ¬ E A B) :
    SecondLift.count A (put z i B) ≤ SecondLift.count A z := by
  apply Finset.sum_le_sum
  intro k _
  by_cases eq : k=i
  · simp [put,eq,hit,miss]
  simp [put,eq]

def Menu (T : Tree 1) (L : List (Tree 1)) :=
  (∀ U ∈ L, Step T U) ∧
  ∀ C D : Tree 1, T.n ≤ C.n → ¬ E C T → T.n < D.n →
    ∃ U ∈ L, ¬ E C U ∧ ¬ E D U

theorem mixedFree {C : Tree 1} {L : List (Tree 1)}
    (top : Top z i) (lt : (z j).n < (z i).n)
    (menu : Menu (z i) L)
    (a : Step (z j) A) (d : Step (z j) B) (diff : ¬ E A B)
    (le : (z i).n ≤ C.n) (miss : ¬ E C (z i))
    (gap : SecondLift.count C z < SecondLift.count C x)
    (large : (z i).n < (y k).n) :
    ∃ U ∈ L, ∃ V, (V = A ∨ V = B) ∧
      ¬ Match x (mixed z i j U V) ∧ ¬ Match y (mixed z i j U V) := by
  obtain ⟨U,l,f,g⟩ := menu.2 _ _ le miss large
  obtain ⟨V,m,n,e⟩ : ∃ V, (V = A ∨ V = B) ∧ Step (z j) V ∧ ¬ E C V := by
    by_cases h : E C A
    · have := ProfileTrees.mono h
      have := a.2
      exact ⟨B,Or.inr rfl,d,fun h' => diff (ProfileTrees.law.trans (reverse h (by omega)) h')⟩
    exact ⟨A,Or.inl rfl,a,h⟩
  refine ⟨U,l,V,m,SecondLift.avoids ((decrease z j e).trans_lt gap) i f,?_⟩
  have ne : i ≠ j := by rintro rfl; omega
  have atI : put z j V i = z i := by simp [put,ne]
  have newTop : Top (put z j V) i := by
    intro r
    rw [atI]
    by_cases t : r=j
    · simp only [put,t,if_true]; have := n.2; omega
    simpa [put,t] using top r
  exact fun h => g (enter newTop (j:=k) (by rw [atI]; exact large) h)

#print axioms mixedGood
#print axioms mixedFree
end TreeThree.SecondProbe
end
