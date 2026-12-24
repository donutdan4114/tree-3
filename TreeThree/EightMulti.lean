import TreeThree.EightMultiOrder

/-! Turn-eight covers with a green leaf in a separate arm. When
there is at least one pure arm, the mixed side omits the other part
of the prohibition. A lone mixed arm remains unrestricted. -/

namespace TreeThree.Eight.Multi
open NativeBranches FundingShapes EJ
open EightCover (Candidate)
open T5 (arms frame)
open Shift (Clean Payload)
open EChain (tag)

variable {w A X Y : Bi} {u : Candidate} {n : Nat} {xs : Fin n → Bi}

open T5 (pair)
open Shift (shape)
open EightCover (two)

private theorem same (X : Bi) : Same X X := ⟨EChain.self _,EChain.self _⟩

private theorem asPair (z X : Bi) (xs : Fin 0 → Bi) :
    Same (pair z X) (frame z (arms X xs)) := by
  have eq : arms X xs = (fun _ : Fin 1 => X) :=
    funext fun i => (congrArg (arms X xs) (Subsingleton.elim (α:=Fin 1) i 0)).trans rfl
  rw [eq]
  exact same _

private theorem pureSide (h : ¬ Has X) :
    ¬ Enters (tag 2) X ∧ ¬ Enters (unary C (tag 1)) X :=
  ⟨fun e => h (into (hasRoot _) e),fun e => h (into (hasRoot _) (into (SevenArms.up _) e))⟩

private def first : Candidate → Bi
  | .gb_g => unary C (leaf B)
  | .bg_g => tag 1
  | _ => unary C (leaf C)

private theorem missing {z : Bi} {xs : Fin (n+1) → Bi} (clear : ∀ i, ¬ Has (xs i))
    (which : u=.gb_g ∨ u=.bg_g ∨ u=.gg_g)
    (no : ¬ Enters (EightCover.shape z u) (frame z (arms X xs))) :
    ¬ Enters (first u) X := by
  intro e
  apply no
  have eq : EightCover.shape z u = frame z (two (first u) (leaf C)) := by
    rcases which with rfl|rfl|rfl <;> rfl
  rw [eq]
  apply MixedOrder.frameEnter
  let f : Fin 2 → Fin (n+1+1) := fun i => if i=0 then 0 else Fin.succ 0
  refine ⟨f,?_,?_⟩
  · intro i j eq
    rcases EJPrelude.twoCases i with rfl|rfl <;> rcases EJPrelude.twoCases j with rfl|rfl
    · rfl
    · exact (Fin.succ_ne_zero (0 : Fin (n+1)) eq.symm).elim
    · exact (Fin.succ_ne_zero (0 : Fin (n+1)) eq).elim
    rfl
  intro i
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact e
  exact DModel.green (clear 0)

private theorem smallArm (which : u=.bg_g ∨ u=.gg_g)
    (no : ¬ Enters (first u) X) :
    ¬ Enters (tag 2) X ∧ ¬ Enters (unary C (tag 1)) X := by
  rcases which with rfl|rfl
  · exact ⟨fun e => no (into (EChain.tagMono (m:=1) (n:=2) (by decide)) e),
      fun e => no (into (SevenArms.up _) e)⟩
  have a : Enters (unary C (leaf C)) (tag 2) := Spare.child _
  have b : Enters (unary C (leaf C)) (unary C (tag 1)) :=
    SevenArms.rise (xs:=fun _ : Fin 1 => tag 1) (i:=0) (Spare.child _)
  exact ⟨fun e => no (into a e),fun e => no (into b e)⟩

private theorem inTag (p : Payload w) : Enters (tag 2) (unary B w) := by
  rcases p with rfl|rfl <;> apply (NativeBranches.exact ..).mpr <;>
    rw [←Patterns.realize_eq,←Patterns.realize_eq] <;> exact Alphabet.fits_iff.mp (by decide +kernel)

private theorem noGB (p : Payload w) : ¬ Enters (unary C (leaf B)) (unary B w) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨_,d⟩
  · contradiction
  exact p.clear (into (SevenArms.up _) d)

private theorem sideCase (clear : ∀ i, ¬ Has (xs i)) (b : Has X) (c : Clean X)
    (which : u=.gb_g ∨ u=.bg_g ∨ u=.gg_g) (no : ¬ Enters (first u) X) :
    ∃ m : Multi w u, Same m.orig (frame (unary B w) (arms X xs)) := by
  rcases which with rfl|h
  · exact ⟨.gb xs clear (some X) ⟨b,no,.inl c⟩,same _⟩
  have ok (i) : Clean (arms X xs i) := by
    cases i using Fin.cases with
    | zero => exact c
    | succ i => exact greenClean (clear i)
  have only (i) (hit : Has (arms X xs i)) : i=0 := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact (clear i hit).elim
  have safe (i) : ¬ Enters (tag 2) (arms X xs i) ∧
      ¬ Enters (unary C (tag 1)) (arms X xs i) := by
    cases i using Fin.cases with
    | zero => exact smallArm h no
    | succ i => exact pureSide (clear i)
  exact ⟨.bg h (arms X xs) ok (fun i j a b => (only i a).trans (only j b).symm) safe,same _⟩

theorem cover (p : Payload w) (uOK : u=.gb_g ∨ u=.bg_g ∨ u=.gg_g)
    (x : Shift.Mark) (no : ¬ Enters (EightCover.shape (unary B w) u) (shape w false x)) :
    Same (unary B w) (shape w false x) ∨
    Same (unary C (unary B w)) (shape w false x) ∨
    (∃ X, Clean X ∧ Same (pair (unary B w) X) (shape w false x)) ∨
    Same (pair (unary B w) (unary B w)) (shape w false x) ∨
    ∃ m : Multi w u, Same m.orig (shape w false x) := by
  cases x with
  | root => exact .inl (same _)
  | plain xs clear =>
    right; right; right; right
    rcases uOK with rfl|h
    · exact ⟨.gb xs clear none trivial,same _⟩
    exact ⟨.bg h xs (fun i => greenClean (clear i)) (fun i _ m _ => (clear i m).elim)
      (fun i => pureSide (clear i)),same _⟩
  | @side n xs clear X b clean =>
    right; right
    cases n with
    | zero => exact .inl ⟨X,clean,asPair _ _ _⟩
    | succ n =>
      exact .inr (.inr (sideCase clear b clean uOK (missing (X:=X) clear uOK no)))
  | @twin n xs clear =>
    right; right; right
    cases n with
    | zero => exact .inl (asPair _ _ _)
    | succ n =>
      right
      have ban := missing (X:=unary B w) clear uOK no
      rcases uOK with rfl|h
      · exact ⟨.gb xs clear (some (unary B w)) ⟨hasRoot _,noGB p,.inr rfl⟩,same _⟩
      exact ((smallArm h ban).1 (inTag p)).elim

#print axioms cover
end TreeThree.Eight.Multi
