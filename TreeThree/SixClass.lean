import TreeThree.SixClassHistory

/-! Exact turn-seven residual lengths for all five clocks. The same
two canonical histories compete, with the same strict wins and ties. -/
namespace TreeThree.SixClass
open TreeResearch GlobalExchange
open Small (Bi E hit)
open DGoal (F L)
open EJPrelude (M blocker)
open Phase (Best Divided)
open Fifth (chain5 stars5)
open MultiOrder (W)
open Opening (Game)
open OpeningLift (wide anyTree)
open BinarySplit (v)
open FriedmanOrderBridge (TREE)
open DFour (Wins)

variable {p Y Z : Bi} {z : FundingShapes.Bi}

theorem wins (h : Row p Y z) :
    W 0 = 7 + value hit p Y (double z) ↔ Wins p := by
  rw [Wins,Fifth.exactResidual h.follow,residual h]
  omega

theorem allIff (h : Row p Y z) :
    (v 0 = 7 + value (wide 0) p Y (double z) ↔ Wins p) ∧
    (TREEn.u 0 = 7 + value (Front.allow 0) p Y (double z) ↔ Wins p) ∧
    (TREEn.w 0 = 7 + value (Collapse.external 0) p Y (double z) ↔ Wins p) ∧
    (TREE 3 = 6 + value anyTree p Y (double z) ↔ Wins p) := by
  have k := Prefix.iff (ready h (.inl rfl))
  simp only [clock,wins h] at k
  exact ⟨k.1,k.2.1,k.2.2.1,Iff.trans (by omega) k.2.2.2⟩

theorem atTreeIff (h : Row p Y z) :
    TREE 3 = 6 + value anyTree p Y (double z) ↔ Wins p := (allIff h).2.2.2

/-- Each branched alternative loses in the unrestricted game,
including when the corresponding fourth move was itself optimal. -/
theorem branchStrict (h : Row p Y z) (k : Fin 2) :
    6 + value anyTree p Y (SixGoal.branch z k) < TREE 3 := by
  have init := ready h (Z:=SixGoal.branch z k) (.inr ⟨k,rfl⟩)
  have limit := Prefix.capTree init
  have if_ := (Prefix.iff init).2.2.2
  simp only [clock] at limit if_
  have gap : 1 + value hit p Y (SixGoal.branch z k) < Fifth.value hit p Y := strict h k
  have hi := Prefix.capColour (ready h (.inl rfl))
  rw [clock] at hi
  have eq := residual h
  omega

theorem joint :
    ∃ p Y z, Row p Y z ∧ Wins p ∧ W 0 = 7 + value hit p Y (double z) ∧
      v 0 = 7 + value (wide 0) p Y (double z) ∧
      TREEn.u 0 = 7 + value (Front.allow 0) p Y (double z) ∧
      TREEn.w 0 = 7 + value (Collapse.external 0) p Y (double z) ∧
      TREE 3 = 6 + value anyTree p Y (double z) := by
  obtain ⟨p,Y,f,w,_⟩ := Fifth.joint
  obtain ⟨z,h⟩ := aRow f
  obtain ⟨a,b,c,d⟩ := allIff h
  exact ⟨p,Y,z,h,w,(wins h).mpr w,a.mpr w,b.mpr w,c.mpr w,d.mpr w⟩

noncomputable def left (A : Game) := value A F chain5 (double (M 2))
noncomputable def right (A : Game) := value A L stars5 (double blocker)

private theorem takeMax {A : Game} {n t : Nat}
    (f : t = n+left A ↔ Wins F) (l : t = n+right A ↔ Wins L)
    (a : n+left A ≤ t) (b : n+right A ≤ t) :
    t = n + max (left A) (right A) := by
  rcases Nat.le_total (DFour.residual L) (DFour.residual F) with u|u
  · have := f.mpr (DTwo.F_wins.mpr u); omega
  have := l.mpr (DTwo.L_wins.mpr u)
  omega

theorem endpoints :
    v 0 = 7 + max (left (wide 0)) (right (wide 0)) ∧
    TREEn.u 0 = 7 + max (left (Front.allow 0)) (right (Front.allow 0)) ∧
    TREEn.w 0 = 7 + max (left (Collapse.external 0)) (right (Collapse.external 0)) ∧
    TREE 3 = 6 + max (left anyTree) (right anyTree) := by
  have l := ready chains (.inl rfl)
  have r := ready stars (.inl rfl)
  obtain ⟨a,b,c,d⟩ := allIff chains
  obtain ⟨e,f,g,h⟩ := allIff stars
  refine ⟨takeMax a e ?_ ?_,takeMax b f ?_ ?_,takeMax c g ?_ ?_,takeMax d h ?_ ?_⟩
  · exact (clock _ _ _ _) ▸ Prefix.capWide l
  · exact (clock _ _ _ _) ▸ Prefix.capWide r
  · exact (clock _ _ _ _) ▸ Prefix.capFront l
  · exact (clock _ _ _ _) ▸ Prefix.capFront r
  · exact (clock _ _ _ _) ▸ Prefix.capHeight l
  · exact (clock _ _ _ _) ▸ Prefix.capHeight r
  · have le := Prefix.capTree l
    rw [clock] at le
    unfold left
    omega
  have le := Prefix.capTree r
  rw [clock] at le
  unfold right
  omega

theorem tree :
    TREE 3 = 6 + max (value anyTree F chain5 (double (M 2)))
      (value anyTree L stars5 (double blocker)) := endpoints.2.2.2

theorem compare :
    (left hit ≤ right hit ↔ left anyTree ≤ right anyTree) ∧
    (right hit ≤ left hit ↔ right anyTree ≤ left anyTree) := by
  have f : TREE 3 = 6 + left anyTree ↔ W 0 = 7 + left hit :=
    (atTreeIff chains).trans (wins chains).symm
  have l : TREE 3 = 6 + right anyTree ↔ W 0 = 7 + right hit :=
    (atTreeIff stars).trans (wins stars).symm
  have a : W 0 = 7 + max (left hit) (right hit) := colour
  have b := endpoints.2.2.2
  omega

theorem tie : left hit = right hit ↔ left anyTree = right anyTree := by
  have := compare
  omega

#print axioms allIff
#print axioms branchStrict
#print axioms joint
#print axioms endpoints
#print axioms tree
#print axioms compare
#print axioms tie
end TreeThree.SixClass
