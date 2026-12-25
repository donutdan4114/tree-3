import TreeThree.DelayMain

/-! One more vertex while missing the spike, the ternary graft and
the selected fourth arm. Only a unary fourth arm can obstruct the
simplest extension. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open RayShape (node project child tipIn up upIn upSize)
open StarWarm (J graft arms leaves)
open PairStart (Big)
variable {n d : Nat} {A C : Tree 1}

private theorem sectorNarrow {f : Fin d → Tree 1} {j : Fin d}
    (hit : E (J (n+1)) (f j)) (c : (node f).n ≤ n+9) : d ≤ 6 := by
  have cost := ProfileTrees.mono hit
  rw [UnaryWarm.jSize] at cost
  have comp : ∑ i : Fin d, ((if i = j then n+3 else 0) + 1) ≤ ∑ i, (f i).n := by
    apply Finset.sum_le_sum
    intro i _
    by_cases e : i = j
    · subst i
      simp
      omega
    simpa [e] using (f i).nonempty
  simp [Finset.sum_add_distrib] at comp
  rw [RayShape.total] at c
  omega

theorem sectorExtend (eq : n+1 = leaves-1) (_a : Big (n+1) A) (_af : Free n A)
    (an : A.n = n+8) (c : Big (n+1) C) (cf : Free n C) (cn : C.n ≤ n+9)
    (miss : ¬ E A C) :
    ∃ V, Big (n+1) V ∧ Free n V ∧ ¬ E A V ∧ E C V ∧ V.n = C.n+1 := by
  -- The extension itself only needs the size of the avoided pattern.
  have hn : 9 ≤ n := by unfold leaves at eq; omega
  have lo := c.2
  by_cases z : E A (up C)
  · obtain ⟨e,g,hA,kA,sA⟩ := RayShape.split A
    have one : e ≤ 1 := by
      by_contra! bad
      exact miss (ProfileTrees.law.trans hA
        (SecondLift.branchDive (by omega) (ProfileTrees.law.trans kA z)))
    obtain ⟨d,f,l,r,sz⟩ := RayShape.split C
    rcases project (ProfileTrees.law.trans c.1.1 l) with ⟨p,inj,_⟩|⟨j,h⟩
    · have le : n+2 ≤ d := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
      have full : d = n+2 := by
        by_contra ne
        exact c.1.2 (ProfileTrees.law.trans (RayShape.anyBush f (by omega)) r)
      subst d
      obtain ⟨X,h,b⟩ := singleArm (f:=f)
        (fun m => cf.1 (ProfileTrees.law.trans m r))
      have price := Nat.le_antisymm (ProfileTrees.mono h) (ProfileTrees.mono b)
      rw [StarWarm.price] at price
      have small : ¬ E (StarWarm.A (n+1)) (up X) :=
        StarWarm.smallNo (by rw [upSize]; omega)
      have bill : (graft (n+1) (up X)).n = C.n+1 := by rw [StarWarm.price,upSize]; omega
      refine ⟨graft (n+1) (up X),
        ⟨OneSpare.graftMid (by rw [upSize]; omega) small,by omega⟩,
        ⟨OneSpare.noTwo (by simp) small,?_⟩,?_,
        ProfileTrees.law.trans (ProfileTrees.law.trans l b) (MixedWarm.extend (upIn _)),bill⟩
      · intro m
        apply cf.2
        exact ProfileTrees.law.trans
          (MixedWarm.extend (SecondLift.branchDive (by decide : 2 ≤ 3) (StarWarm.reflect m)))
          (ProfileTrees.law.trans h r)
      intro m
      have bounded (i) : (arms (n+1) (up X) i).n+2 ≤ (node g).n := by
        cases i using Fin.cases with
        | zero => simp [arms,upSize]; omega
        | succ i => simp [arms]; omega
      have := SecondLift.shortDegree (by omega : 2 ≤ (node g).n) bounded
        (ProfileTrees.law.trans kA m)
      omega
    have narrow := sectorNarrow h (by omega)
    have pos := j.isLt
    have ext := SecondLift.extraExt f
    have sub := ProfileTrees.law.trans l ext.1
    have bill : (node (SecondLift.extra f)).n = C.n+1 := by rw [ext.2]; omega
    have keep {k : Nat} {p : Fin k → Tree 1} (lt : d+1 < k)
        (no : ¬ E (node p) C) : ¬ E (node p) (node (SecondLift.extra f)) := by
      intro m
      obtain ⟨i,hit⟩ := Inside.down lt m
      apply no
      apply ProfileTrees.law.trans _ r
      cases i using Fin.cases with
      | zero => exact ProfileTrees.law.trans hit (tipIn _)
      | succ i => exact ProfileTrees.law.trans hit (child f i)
    refine ⟨node (SecondLift.extra f),
      ⟨⟨ProfileTrees.law.trans c.1.1 sub,keep (by omega : d+1 < n+3) c.1.2⟩,by omega⟩,
      ⟨keep (by omega : d+1 < n+2) cf.1,keep (by omega : d+1 < n+2) cf.2⟩,?_,sub,bill⟩
    intro m
    have no : ¬ E (node g) (node f) :=
      fun u => miss (ProfileTrees.law.trans hA (ProfileTrees.law.trans u r))
    have := SecondLift.extraDegree no (ProfileTrees.law.trans kA m)
    omega
  exact ⟨up C,⟨JointWarm.Middle.raise (by omega) c.1,by rw [upSize]; omega⟩,
    ⟨fun m => cf.1 (SecondLift.branchDive (by omega : 2 ≤ n+2) m),
      fun m => cf.2 (SecondLift.branchDive (by omega : 2 ≤ n+2) m)⟩,
    z,upIn _,(SecondLift.upExt C).2⟩

#print axioms sectorExtend
end TreeThree.AfterSpike
end
