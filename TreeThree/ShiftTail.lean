import TreeThree.ShiftGood

/-! Four decreasing blue-rooted trees contain no green ancestor of
a blue vertex. Each is below the permitted four-vertex tag. -/
namespace TreeThree.ShiftTail
open TreeResearch NativeBranches FundingShapes EJ
open EChain (tag tagMono)
open Small (hit E)
open Shift (Payload)

variable {p Y : Small.Bi} {w A : Bi} {t : Nat}

private theorem step (hw : Payload w) : Enters (tag 2) (unary B w) := by
  rcases hw with rfl|rfl
  · exact tagMono (by decide : 2 ≤ 3)
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,id,fun _ _ h => h,fun _ => ?_⟩
  apply (constructorLaw ..).mpr
  exact .inl ⟨rfl,fun _ => 0,fun _ _ _ => Subsingleton.elim (α:=Fin 1) _ _,
    fun _ => EChain.self (leaf C)⟩

private theorem under (r : Shift.Order p Y w) (b : Has A) (e : Enters A (unary B w)) :
    Seven.permit hit p Y (unary B w) 0 0 (real A) ∧
      ¬ E (real (unary C (leaf B))) (real A) := by
  have no {X : Small.Bi} (h : ¬ E X (real (unary B w))) : ¬ E X (real A) :=
    fun cmp => h (ProfileTrees.law.trans cmp ((NativeBranches.exact ..).mp e))
  have m : hit (real A) := by
    obtain ⟨f⟩ := (NativeBranches.exact ..).mp b
    intro pure
    have bad : (0 : Fin 2) = 1 := (f.label (0 : Fin 1)).symm.trans (pure _)
    contradiction
  obtain ⟨⟨⟨⟨⟨_,first,second⟩,four⟩,five⟩,six⟩,seven⟩ := ShiftGood.unitValid r .root
  refine ⟨⟨⟨⟨⟨⟨m,no first,no second⟩,no four⟩,no five⟩,no six⟩,no seven⟩,no ?_⟩
  intro cmp
  have h := (NativeBranches.exact ..).mpr cmp
  rcases (constructorLaw ..).mp h with ⟨bad,_⟩|⟨_,dive⟩
  · contradiction
  exact r.payload.clear (into (rootChild (a:=fun _ : Fin 1 => leaf B) 0) dive)

private theorem smaller {X Y : Small.Bi} (h : Y.n < X.n) : ¬ E X Y :=
  fun ⟨f⟩ => Nat.not_le_of_lt h (NativeChildren.finiteInjection f.f (fun _ _ => f.inj))

theorem tail (r : Shift.Order p Y w) (large : 4 ≤ t) :
    ∃ xs : List Small.Bi, TreeLegal t xs ∧ xs.length = 4 ∧
      ∀ T ∈ xs, Seven.permit hit p Y (unary B w) 0 0 T ∧ ¬ E (real (unary C (leaf B))) T := by
  have sz : (real (unary B w)).n = 4 := r.payload.size
  refine ⟨[real (unary B w),real (tag 2),real (tag 1),real (leaf B)],?_,rfl,?_⟩
  · have h2 : (real (tag 2)).n = 3 := rfl
    have h1 : (real (tag 1)).n = 2 := rfl
    have h0 : (real (leaf B)).n = 1 := rfl
    refine ⟨by omega,?_,by omega,?_,by omega,?_,by omega,by simp,trivial⟩
    all_goals
      intro X m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      apply smaller
      rcases m with rfl|m
      all_goals first | omega | rcases m with rfl|rfl <;> omega
  intro T m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact under r (hasRoot _) (EChain.self _)
  · exact under r (hasRoot _) (step r.payload)
  · exact under r (hasRoot _) (into (tagMono (by decide : 1 ≤ 2)) (step r.payload))
  exact under r (hasRoot _) (hasRoot _)

#print axioms tail
end TreeThree.ShiftTail
