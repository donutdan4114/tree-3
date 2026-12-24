import TreeThree.SecondLiftTree

/-! Two surviving extensions at every allowance above the minimum,
including the equal-arm-size case in either residual game. -/
noncomputable section
namespace TreeThree.SecondLift
open TreeResearch TrioNext TagTail
open QuadPhase (Trio Match cost)
open TrioMore (Three Pair)
open TagPeak (Lift)
open ProfileTrees (E)
variable {x z : Trio} {P : Trio → Prop} {b : Nat}

theorem above (r : Rule P b) (pz : P z) (eq : cost x = cost z)
    (large : b < cost z) (no : ¬ Match x z) :
    ∃ a c, Lift P z a ∧ Lift P z c ∧ ¬ Match a c ∧ ¬ Match x a ∧ ¬ Match x c := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun j => (z j).n)
    ⟨0,Finset.mem_univ _⟩
  have top (j) : (z j).n ≤ (z i).n := h j (Finset.mem_univ _)
  have big : 4 ≤ (z i).n := by
    by_contra! small
    have total := roomTotal r pz
    have zero (j) : room z j = 0 := by have := top j; unfold room; omega
    simp [zero] at total
    omega
  have little : 3 ≤ (z i).n := by omega
  obtain ⟨U,L,u,l,eu,el,diff,_⟩ := RayShape.separate little
  by_cases all : ¬ Match x (put z i U) ∧ ¬ Match x (put z i L)
  · exact ⟨_,_,liftAt r pz little u eu,liftAt r pz little l el,distinct top u diff,all⟩
  obtain ⟨A,size,miss,gap⟩ : ∃ A : Tree 1, (z i).n ≤ A.n ∧ ¬ E A (z i) ∧ count A z < count A x := by
    by_cases q : Match x (put z i U)
    · exact critical top eq no q
    exact critical top eq no (Classical.byContradiction (fun k => all ⟨q,k⟩))
  obtain ⟨B,C,p,q,bc,hb,hc⟩ := escape big size miss
  exact ⟨_,_,liftAt r pz little p.2 p.1,liftAt r pz little q.2 q.1,
    distinct top p.2 bc,avoids gap _ hb,avoids gap _ hc⟩

theorem tripleTwo (pz : Three z) (eq : cost x = cost z)
    (large : 9 < cost z) (no : ¬ Match x z) :
    ∃ a c, Lift Three z a ∧ Lift Three z c ∧ ¬ Match a c ∧ ¬ Match x a ∧ ¬ Match x c :=
  above (.inr ⟨rfl,rfl⟩) pz eq large no

theorem pairTwo (pz : Pair z) (eq : cost x = cost z)
    (large : 7 < cost z) (no : ¬ Match x z) :
    ∃ a c, Lift Pair z a ∧ Lift Pair z c ∧ ¬ Match a c ∧ ¬ Match x a ∧ ¬ Match x c :=
  above (.inl ⟨rfl,rfl⟩) pz eq large no

#print axioms above
#print axioms tripleTwo
#print axioms pairTwo
end TreeThree.SecondLift
end
