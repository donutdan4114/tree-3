import TreeThree.SecondShadow

/-! Two tests growing the same largest arm twice. To omit both tests
of a wrong proposal, the first and second moves must block one each. -/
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

def Twice (T U : Tree 1) := ∃ V, Step T V ∧ Step V U

theorem twice {T : Tree 1} (big : 3 ≤ T.n) :
    ∃ A B, Twice T A ∧ Twice T B ∧ ∀ C : Tree 1, 3 ≤ C.n → E C A → E C B → E C T := by
  obtain ⟨d,f,tf,ft,s⟩ := split T
  have pos := SecondRay.positive (f:=f) (by omega)
  obtain ⟨a,b⟩ := SecondRay.leafStep f
  refine ⟨up (up T),node (SecondRay.leaf (SecondRay.leaf f)),
    ⟨up T,SecondRay.upStep T,SecondRay.upStep _⟩,
    ⟨node (SecondRay.leaf f),⟨ProfileTrees.law.trans tf a,b.trans (by omega)⟩,
      SecondRay.leafStep _⟩,?_⟩
  intro C ge ea eb
  obtain ⟨e,g,cg,gc,_⟩ := split C
  by_cases h : 2 ≤ e
  · exact ProfileTrees.law.trans cg (SecondLift.branchDive h
      (SecondLift.branchDive h (ProfileTrees.law.trans gc ea)))
  exact ProfileTrees.law.trans cg (ProfileTrees.law.trans
    (SecondRay.removeLeaf pos (by omega)
      (SecondRay.removeLeaf (by omega) (by omega) (ProfileTrees.law.trans gc eb))) ft)

theorem high (more : cost z < cost y) (a : Match y (put z i A)) :
    ∃ j, (z i).n < (y j).n := by
  by_contra! small
  obtain ⟨j,⟨p,h,f⟩,_⟩ := Second.replace.mp a
  have le : (∑ k, (y k).n) ≤ ∑ k, (z (p k)).n := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    by_cases e : k=j
    · simpa [e,h] using small j
    exact ProfileTrees.mono (f _ e)
  rw [Second.sumPerm] at le
  exact (not_le_of_gt more) (by simpa [Fin.sum_univ_succ,cost,Nat.add_assoc] using le)

/-- A source arm larger than all unchanged slots must use the modified one. -/
theorem enter (top : Top z i) (big : (z i).n < (y j).n)
    (e : Match y (put z i A)) : E (y j) A := by
  obtain ⟨g,_,h⟩ := e
  have u := h j
  by_cases l : g j = i
  · simpa [put,l] using u
  have small : E (y j) (z (g j)) := by simpa [put,l] using u
  exact (not_le_of_gt big ((ProfileTrees.mono small).trans (top _))).elim

theorem forced (top : Top z i) (big : 3 ≤ (z i).n) (eq : cost x = cost z)
    (more : cost z < cost y) (no : ¬ Match x z)
    (both : ∀ C : Tree 1, 3 ≤ C.n → E C A → E C B → E C (z i))
    (u : Match x (put z i A) ∨ Match y (put z i A))
    (v : Match x (put z i B) ∨ Match y (put z i B)) :
    (∃ C : Tree 1, (z i).n ≤ C.n ∧ ¬ E C (z i) ∧
      SecondLift.count C z < SecondLift.count C x) ∧
    ∃ j, (z i).n < (y j).n := by
  have one : ¬ (Match x (put z i A) ∧ Match x (put z i B)) := by
    rintro ⟨a,b⟩
    obtain ⟨C,h,miss,d⟩ := critical top eq no a
    exact miss (both C (big.trans h) (Classical.byContradiction fun e => SecondLift.avoids d i e a)
      (Classical.byContradiction fun e => SecondLift.avoids d i e b))
  have two : ¬ (Match y (put z i A) ∧ Match y (put z i B)) := by
    rintro ⟨a,b⟩
    obtain ⟨j,h⟩ := high more a
    have m := both (y j) (by omega) (enter top h a) (enter top h b)
    exact not_le_of_gt h (ProfileTrees.mono m)
  rcases u with h|h
  · exact ⟨critical top eq no h,high more (v.resolve_left fun a => one ⟨h,a⟩)⟩
  exact ⟨critical top eq no (v.resolve_right fun a => two ⟨h,a⟩),high more h⟩

theorem twiceLift (r : Rule P b) (pz : P z) (big : 3 ≤ (z i).n)
    (test : Twice (z i) A) :
    P (put z i A) ∧ Match z (put z i A) ∧ cost (put z i A) = cost z + 2 := by
  obtain ⟨V,f,g⟩ := test
  have a := liftAt r pz big f.2 f.1
  have t : put z i V i = V := by simp [put]
  have l := liftAt (i:=i) (B:=A) r a.1 (by rw [t]; have := f.2; omega)
    (by rw [t]; exact g.2) (by rw [t]; exact g.1)
  have h : put (put z i V) i A = put z i A := by
    funext k
    by_cases p : k = i <;> simp [put,p]
  unfold Lift at l
  rw [h] at l
  exact ⟨l.1,law.trans a.2.1 l.2.1,l.2.2.trans (congrArg (·+1) a.2.2)⟩

#print axioms twice
#print axioms forced
#print axioms twiceLift
end TreeThree.SecondProbe
end
