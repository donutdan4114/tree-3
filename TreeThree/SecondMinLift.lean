import TreeThree.SecondShadow

/-! Two different minimum-cost shapes cannot each leave the other with
just one possible extension. No classification of small trees is needed. -/
noncomputable section
namespace TreeThree.SecondMin
open TreeResearch TrioNext TagTail Second
open QuadPhase (Trio Match cost)
open ProfileTrees (E)
open TagPeak (Lift)
open scoped Classical
variable {x z : Trio} {P : Trio → Prop} {b : Nat}
variable {i j : Fin 3} {A B : Tree 1}

/-- Two distinct lifts of z avoiding x. -/
def Rich (P : Trio → Prop) (x z : Trio) :=
  ∃ a c, Lift P z a ∧ Lift P z c ∧ ¬ Match a c ∧ ¬ Match x a ∧ ¬ Match x c

open SecondLift (hit countMono)

/-- Growing two different maximal arm types gives different shapes.
The new largest arms must be matched to one another. Count arms
containing the original i-th arm to distinguish the others. -/
theorem distinctSlots (top : Top z i) (a : Lift P z (put z i A))
    (c : Lift P z (put z j B)) (different : ¬ E (z i) (z j)) :
    ¬ Match (put z i A) (put z j B) := by
  intro m
  have old : E (z i) A := putCancel (z:=z) (i:=i) (by rw [putSelf]; exact a.2.1)
  have enter : E (z i) B := by
    obtain ⟨f,_,h⟩ := m
    have size := put_cost (x:=z) (i:=i) (A:=A)
    have := a.2.2
    have u := h i
    by_cases q : f i=j
    · exact ProfileTrees.law.trans old (by simpa [put,q] using u : E A B)
    have l := ProfileTrees.mono u
    simp [put,q] at l
    have := top (f i)
    omega
  have ne : j ≠ i := fun eq => different (by rw [eq]; exact ProfileTrees.law.refl _)
  have rev := reverseMatch m (a.2.2.trans c.2.2.symm)
  apply not_lt_of_ge (countMono rev (z i))
  apply Finset.sum_lt_sum
  · intro k _
    by_cases e : k=i
    · subst k
      simp [put,ne.symm,hit,old,ProfileTrees.law.refl]
    by_cases l : k=j
    · subst k
      simp [put,ne,hit,enter,different]
    simp [put,e,l]
  exact ⟨j,Finset.mem_univ _,by simp [put,ne,hit,enter,different]⟩

/-- If all live lifts coincide, all largest arms are equivalent. -/
theorem uniform (r : Rule P b) (px : P x) (pz : P z) (eq : cost x = cost z)
    (no : ¬ Match x z) (poor : ¬ Rich P x z) (ti : Top z i) (tj : Top z j) :
    E (z i) (z j) := by
  by_contra ne
  obtain ⟨A,a,f⟩ := liveTop r px pz (by omega) ti no
  obtain ⟨B,c,g⟩ := liveTop r px pz (by omega) tj no
  exact poor ⟨_,_,a,c,distinctSlots ti a c ne,f,g⟩

private theorem other (r : Rule P b) (px : P x) (k : Fin 3) :
    ∃ l, l ≠ k ∧ 3 ≤ (x l).n := by
  have pick : ∀ i j : Fin 3, ∃ l, l ≠ i ∧ l ≠ j := by decide
  rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨i,_,h⟩ := px
    obtain ⟨l,a,c⟩ := pick k i
    exact ⟨l,a,h l c⟩
  obtain ⟨l,a,_⟩ := pick k k
  exact ⟨l,a,px l⟩

private theorem atTop (r : Rule P b) (px : P x) (cx : cost x = b)
    (l : 3 ≤ (x i).n) : Top x i := by
  intro j
  have := r.arm px j
  omega

/-- For distinct shapes of minimum cost, at least one has two lifts
avoiding the other. If both failed, both would have uniform active arms.
A lift of z blocked by x has one active arm of x matching an unchanged
arm, so uniformity would already give a match of x into z. -/
theorem eitherRich (r : Rule P b) (px : P x) (pz : P z) (cx : cost x = b)
    (cz : cost z = b) (no : ¬ Match x z) : Rich P x z ∨ Rich P z x := by
  by_cases a : Rich P x z
  · exact Or.inl a
  right
  by_contra c
  have eq := cx.trans cz.symm
  have nz : ¬ Match z x := fun h => no (reverseMatch h eq.symm)
  obtain ⟨i,top⟩ := topExists z
  have big := topBig r pz top
  obtain ⟨U,V,u,v,eu,ev,ne,_⟩ := RayShape.separate big
  obtain ⟨A,hit⟩ : ∃ A, Match x (put z i A) := by
    by_contra! fail
    exact a ⟨_,_,SecondLift.liftAt r pz big u eu,SecondLift.liftAt r pz big v ev,
      SecondLift.distinct top u ne,fail U,fail V⟩
  obtain ⟨k,⟨p,hp,h⟩,_⟩ := replace.mp hit
  have miss : ¬ E (x k) (z i) := by
    intro e
    apply no
    rw [←putSelf z i]
    exact replace.mpr ⟨k,⟨p,hp,h⟩,e⟩
  have kbig := sizeOfBlocker r px miss
  obtain ⟨l,lk,lbig⟩ := other r px k
  have fit := h l lk
  have pbig := lbig.trans (ProfileTrees.mono fit)
  have first := uniform r pz px eq.symm nz c (atTop r px cx kbig) (atTop r px cx lbig)
  have last := uniform r px pz eq no a (atTop r pz cz pbig) top
  exact miss (ProfileTrees.law.trans first (ProfileTrees.law.trans fit last))

#print axioms distinctSlots
#print axioms eitherRich
end TreeThree.SecondMin
end
