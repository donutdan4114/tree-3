import TreeThree.DSibPlan

/-! Two marks with different parents in a root branch witness the
pattern 11(01,101). Each of the nine sibling exclusions embeds in
this single pattern. Construct the marked branch representation by
following a child containing 101 while one exists. -/
namespace TreeThree.DSib
open NativeBranches FundingShapes EJ DModel
open EChain (tag)
open Small (E)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem common {p : Small.Bi} (h : p ∈ DGoal.siblings) :
    E p (real (unary C clash)) := by
  rw [←Patterns.realize_eq]
  simp only [DGoal.siblings,DFour.bent,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact Alphabet.fits_iff.mp (by decide +kernel)

theorem allowed {T p : Small.Bi} (m : p ∈ DGoal.siblings) (h : DGoal.Eligible p T) :
    ¬ Enters (unary C clash) (raw (DModel.view T)) := by
  intro cmp
  obtain ⟨a⟩ := common m
  obtain ⟨b⟩ := (NativeBranches.exact ..).mp cmp
  obtain ⟨c⟩ := (original h.1).2
  exact h.2 ⟨c.comp (b.comp a)⟩

private theorem nonmark {T : Bi} (clear : ¬ Has T) : ¬ Enters long (unary B T) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨_,dive⟩
  · contradiction
  exact noTag clear 1 (into (rootChild (a:=fun _ : Fin 1 => V) 0) dive)

private theorem endItem (x : Obj) (h : ¬ Enters long (raw x)) :
    ∃ y, Item (raw x) y := by
  cases x with
  | blue t clear => exact ⟨_,.marked clear⟩
  | bare =>
    exact ⟨_,.plain (tagLt (by decide : 0 < 1)) (limitedTag (k:=0) (by decide))⟩
  | one xs =>
    have no : Free (raw (.one xs)) := fun e => h (longHit e)
    exact ⟨_,.plain no (limitedFree (DModel.clean _) no)⟩

theorem track (x : Obj) (no : ¬ Enters clash (raw x)) (yes : Enters long (raw x)) :
    ∃ y, Track (raw x) y := by
  induction x with
  | bare =>
    obtain ⟨i,_⟩ := forcedDive _ _ _ _ (by decide : 0 < 1) yes
    exact i.elim0
  | blue _ clear => exact (nonmark clear yes).elim
  | @one n xs ih =>
    rw [raw] at no yes ⊢
    by_cases h : ∃ i, Enters long (raw (xs i))
    · obtain ⟨i,hi⟩ := h
      obtain ⟨t,ht⟩ := ih i (fun e =>
        no (into e (rootChild (a:=fun i => raw (xs i)) i))) hi
      let ys (j : Fin n) := if j=i then t else raw (xs j)
      refine ⟨graft C ys,.step i ?_ ?_⟩
      · intro j ne
        have free : Free (raw (xs j)) := fun e =>
          no (clashHere (i:=j) (j:=i) ne e hi)
        rw [show ys j = raw (xs j) from if_neg ne]
        exact ⟨rfl,free,limitedFree (DModel.clean _) free⟩
      rw [show ys i = t from if_pos rfl]
      exact ht
    have noKids (i : Fin n) := endItem (xs i) (fun e => h ⟨i,e⟩)
    have pos : 0 < n := by
      obtain ⟨j,_⟩ := tagDive (into (rootChild (a:=fun _ : Fin 1 => V) 0) yes)
      exact Nat.zero_lt_of_lt j.isLt
    exact ⟨_,.bottom pos (ys:=fun i => (noKids i).choose) (fun i => (noKids i).choose_spec)⟩

private theorem branch (x : Obj) (ok : ¬ Enters clash (raw x)) :
    ∃ r : Part, r.orig = raw x ∧ 0 < r.kind := by
  cases x with
  | bare =>
    exact ⟨.ordinary (leaf B) (tagLt (by decide : 0 < 1))
      (limitedTag (k:=0) (by decide)),rfl,by decide⟩
  | blue T clear => exact ⟨.direct T clear,rfl,by rw [Part.kind]; decide⟩
  | one xs =>
    by_cases free : Free (raw (.one xs))
    · exact ⟨.ordinary _ free (limitedFree (DModel.clean _) free),rfl,by rw [Part.kind]; decide⟩
    obtain ⟨t,h⟩ := track _ ok (longHit (Classical.byContradiction free))
    exact ⟨.branch _ _ h,rfl,by rw [Part.kind]; decide⟩

theorem present (x : Obj) (mark : Has (raw x)) (ok : ¬ Enters (unary C clash) (raw x)) :
    ∃ r : Plan, r.orig = raw x := by
  cases x with
  | bare => exact ⟨.single .blank rfl,rfl⟩
  | blue T clear => exact ⟨.single (.solid T clear) rfl,rfl⟩
  | @one n xs =>
    obtain ⟨i,_⟩ := hasNode.mp mark
    have pos : 0 < n := Nat.zero_lt_of_lt i.isLt
    have each (j) := branch (xs j)
      (fun e => ok (deeper (xs:=fun k => raw (xs k)) (i:=j) e))
    let rs (j) := (each j).choose
    refine ⟨.mixed rs pos (fun j => (each j).choose_spec.2),?_⟩
    rw [Plan.orig,raw]
    exact congrArg (graft C) (funext fun j => (each j).choose_spec.1)

noncomputable def plan (T : Small.Bi) : Plan := by
  classical
  exact if h : ∃ r : Plan, r.orig = raw (DModel.view T) then h.choose else .single .blank rfl

theorem selected {T p : Small.Bi} (m : p ∈ DGoal.siblings) (h : DGoal.Eligible p T) :
    (plan T).orig = raw (DModel.view T) := by
  have yes := present _ (DModel.mark h.1) (allowed m h)
  rw [plan,dif_pos yes]
  exact yes.choose_spec

#print axioms common
#print axioms selected
end TreeThree.DSib
