import TreeThree.EightCover

/-! Legal and distinct residual moves of full size.
Cancel the common tag before any finite comparisons. -/
namespace TreeThree.Eight
open NativeBranches FundingShapes
open EJ (Has into)
open EightCover (Candidate shape two three)
open ShiftReplay (Moves)
open T5 (frame arms)
open Small (E)

def Full (u : Candidate) := u ≠ .gg ∧ u ≠ .bg

noncomputable def choice (z : Bi) (u : Candidate) := real (shape z u)

variable {p Y : Small.Bi} {w x : Bi} {n : Nat}

theorem size (s : Shift.Payload w) (u : Candidate) (h : Full u) :
    (choice (unary B w) u).n = 8 := by
  change (shape (unary B w) u).nodes.length = 8
  exact (EightCover.small s.size u).trans (if_neg (not_or.mpr h))

theorem plain (r : Shift.Order p Y w) (xs : Fin n → Bi)
    (clear : ∀ i, ¬ Has (xs i)) :
    Moves p Y w (real (frame (unary B w) xs)) := by
  have h := ShiftGood.valid r (.plain xs clear)
  have cmp : E (real (frame (unary B w) xs)) (real (frame (unary B w) (arms w xs))) :=
    (NativeBranches.exact ..).mp (MixedOrder.frameEnter
      (ShiftOrder.skip ⟨id,Function.injective_id,fun i => EChain.self (xs i)⟩ w) _)
  have mark : Has (frame (unary B w) xs) := into (EJ.hasRoot _) (MixedOrder.main _)
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp mark
  have hit : Small.hit (real (frame (unary B w) xs)) :=
    fun no => absurd ((f.label (0 : Fin 1)).symm.trans (no _)) (by decide)
  obtain ⟨⟨⟨⟨⟨_,a,b⟩,c⟩,d⟩,e⟩,g⟩ := h
  exact ⟨⟨⟨⟨⟨hit,fun m => a (ProfileTrees.law.trans m cmp),
      fun m => b (ProfileTrees.law.trans m cmp)⟩,fun m => c (ProfileTrees.law.trans m cmp)⟩,
    fun m => d (ProfileTrees.law.trans m cmp)⟩,fun m => e (ProfileTrees.law.trans m cmp)⟩,
    fun m => g (ProfileTrees.law.trans m cmp)⟩

theorem blue (r : Shift.Order p Y w) (x : Bi) (xs : Fin n → Bi)
    (clear : ∀ i, ¬ Has (xs i)) (b : Has x) (g : Shift.Clean x) :
    Moves p Y w (real (frame (unary B w) (arms x xs))) :=
  ShiftGood.valid r (.side xs clear x b g)

theorem green : ¬ Has (leaf C) := EChain.blue_not_stem _ 0
theorem stem : ¬ Has (unary C (leaf C)) := EChain.blue_not_stem _ 1

theorem cleanB : Shift.Clean (leaf B) :=
  ⟨T5Short.leafGood T5.chain,T5Short.leafGood T5.stars⟩

theorem cleanBG : Shift.Clean (unary B (leaf C)) :=
  ⟨T5.Good.tiny T5.chain .marked,T5.Good.tiny T5.stars .marked⟩

theorem valid (r : Shift.Order p Y w) (u : Candidate) (h : Full u) :
    Moves p Y w (choice (unary B w) u) ∧ (choice (unary B w) u).n = 8 := by
  refine ⟨?_,size r.payload u h⟩
  cases u with
  | gg => exact (h.1 rfl).elim
  | bg => exact (h.2 rfl).elim
  | ggg =>
    apply plain r (three (leaf C))
    intro i
    rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl <;> exact green
  | bgg =>
    refine blue r (leaf B) (two (leaf C) (leaf C)) ?_ (EChain.self _) cleanB
    intro i
    rcases EJPrelude.twoCases i with rfl|rfl <;> exact green
  | gg_g =>
    apply plain r (two (unary C (leaf C)) (leaf C))
    intro i
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact stem
    exact green
  | b_gg =>
    exact blue r (leaf B) (fun _ : Fin 1 => unary C (leaf C))
      (fun _ => stem) (EChain.self _) cleanB
  | bg_g =>
    exact blue r (unary B (leaf C)) (fun _ : Fin 1 => leaf C)
      (fun _ => green) (EJ.hasRoot _) cleanBG
  | gb_g =>
    exact blue r (unary C (leaf B)) (fun _ : Fin 1 => leaf C)
      (fun _ => green) (SevenArms.up _) (ShiftGood.unitClean cleanB)

private def arity : Candidate → Nat
  | .ggg | .bgg => 3
  | _ => 2

private def forest : (u : Candidate) → Fin (arity u) → Bi
  | .gg => two (leaf C) (leaf C)
  | .bg => two (leaf B) (leaf C)
  | .ggg => three (leaf C)
  | .bgg => three (leaf B)
  | .gg_g => two (unary C (leaf C)) (leaf C)
  | .b_gg => two (leaf B) (unary C (leaf C))
  | .bg_g => two (unary B (leaf C)) (leaf C)
  | .gb_g => two (unary C (leaf B)) (leaf C)

private theorem asFrame (z : Bi) (u : Candidate) : choice z u = real (frame z (forest u)) := by
  cases u <;> rfl

private theorem tiny (u : Candidate) : ∀ i, (forest u i).nodes.length ≤ 2 := by
  cases u <;> decide

/-- Test the weaker condition that every side has a target.
Distinct arms need not have distinct targets in this test. -/
private def covers (u v : Candidate) : Bool :=
  decide (∀ i : Fin (arity u), ∃ j : Fin (arity v),
    Alphabet.fits (Patterns.realize (forest u i)) (Patterns.realize (forest v j)) = true)

private theorem test (s : Shift.Payload w) (u v : Candidate)
    (cmp : E (choice (unary B w) u) (choice (unary B w) v)) :
    covers u v = true := by
  rw [asFrame,asFrame] at cmp
  have free (i) : ¬ Enters (unary B w) (forest v i) := by
    intro e
    have le := (EChain.mono e).trans (tiny v i)
    rw [s.size] at le
    contradiction
  obtain ⟨f,_,sub⟩ := MixedOrder.frameMatch s.size free ((NativeBranches.exact ..).mpr cmp)
  apply decide_eq_true
  intro i
  refine ⟨f i,?_⟩
  rw [Patterns.realize_eq,Patterns.realize_eq]
  exact Alphabet.fits_iff.mpr ((NativeBranches.exact ..).mp (sub i))

private theorem table (u v : Candidate) (hu : Full u) (hv : Full v) :
    covers u v = true → covers v u = true → u = v := by
  cases u <;> cases v <;> first
    | exact (hu.1 rfl).elim
    | exact (hu.2 rfl).elim
    | exact (hv.1 rfl).elim
    | exact (hv.2 rfl).elim
    | exact fun _ _ => rfl
    | decide +kernel

theorem distinct (s : Shift.Payload w) (u v : Candidate) (hu : Full u) (hv : Full v)
    (cmp : E (choice (unary B w) u) (choice (unary B w) v)) : u = v := by
  have back := DUnique.reverse cmp ((size s u hu).trans (size s v hv).symm)
  exact table u v hu hv (test s u v cmp) (test s v u back)

#print axioms distinct
#print axioms valid
end TreeThree.Eight
