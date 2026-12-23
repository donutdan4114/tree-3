import TreeThree.EKTwoReflect
import TreeThree.ELOneSafe

/-! The input and every copy use the same off-spine subtrees. -/
namespace TreeThree.EKTwo
open NativeBranches FundingShapes EJ ELOne
open EChain (Obj raw amt)
open EFunded (Eligible)
open Small (E hit)
open EJPrelude (M)
open OpeningHC (D)
open Opening (after)

def plug {n : Nat} (xs : Fin n → Bi) (i : Fin n) (b : Bi) (j : Fin n) :=
  if j=i then b else xs j

inductive Run : Bi → (Nat → Bi) → Prop where
  | bottom {n : Nat} (ts : Fin n → Record) :
      Run (Plan.mixed ts).orig (Plan.mixed ts).code
  | step {n : Nat} {xs : Fin n → Bi} {f : Nat → Bi} (i : Fin n)
      (side : ∀ j, j ≠ i → ¬ Has (xs j))
      (next : Run (xs i) f) :
      Run (graft C xs) (fun d => graft C (plug xs i (f d)))

theorem rel {x : Bi} {f : Nat → Bi} (h : Run x f) (d : Nat) : Spine x (f d) := by
  induction h with
  | bottom ts => exact .bottom ts d
  | step i side _ ih =>
    refine .step i ?_ ?_
    · intro j ne
      simp only [plug,if_neg ne,true_and]
      exact side j ne
    simp only [plug,if_true]
    exact ih

theorem terminal {x y : Bi} (h : Spine x y) : Terminal y := by
  induction h with
  | bottom ts d => exact terminalMixed ts d
  | step i side _ ih =>
    apply terminalNode
    intro j
    by_cases eq : j=i
    · subst j; exact ih
    exact terminalClear (side j eq).2

theorem shape (x : Obj) (ok : Clear (raw x)) (green : Enters (leaf C) (raw x)) :
    ∃ f, Run (raw x) f := by
  induction x with
  | zero k =>
    rcases (constructorLaw ..).mp green with ⟨bad,_⟩|⟨_,dive⟩
    · contradiction
    exact (notLeaf dive).elim
  | @one n ys ih =>
    rw [raw] at ok ⊢
    by_cases h : ∃ i, Enters banned (raw (ys i))
    · obtain ⟨i,e⟩ := h
      have g : Enters (leaf C) banned :=
        (constructorLaw ..).mpr (.inl ⟨rfl,Fin.elim0,fun u => u.elim0,fun u => u.elim0⟩)
      obtain ⟨f,w⟩ := ih i (fun cmp => ok (into cmp (rootChild (a:=fun j => raw (ys j)) i))) (into g e)
      exact ⟨_,.step i (sides (xs:=fun j => raw (ys j)) ok e) w⟩
    have no (i) : ¬ Enters banned (raw (ys i)) := fun e => h ⟨i,e⟩
    let ts (i : Fin n) := (represent (ys i) (no i)).choose
    have eq : (Plan.mixed ts).orig = graft C (fun i => raw (ys i)) :=
      congrArg (graft C) (funext fun i => (represent (ys i) (no i)).choose_spec)
    rw [←eq]
    exact ⟨_,.bottom ts⟩

def Mode (x : Bi) (f : Nat → Bi) :=
  Run x f ∨ ∃ k, x = (Plan.pure k).orig ∧ f = (Plan.pure k).code

theorem existsMode (a : Obj) (ok : Clear (raw a)) : ∃ f, Mode (raw a) f := by
  cases a with
  | zero k => exact ⟨_,.inr ⟨k,rfl,rfl⟩⟩
  | one xs =>
    obtain ⟨f,h⟩ := shape _ ok
      ((constructorLaw ..).mpr (.inl ⟨rfl,Fin.elim0,fun u => u.elim0,fun u => u.elim0⟩))
    exact ⟨f,.inl h⟩

theorem reverse {x y : Bi} {f g : Nat → Bi} (a : Mode x f) (b : Mode y g)
    {d e : Nat} (he : e < 61) (cmp : Enters (f d) (g e)) : Enters x y := by
  rcases a with u|⟨k,rfl,rfl⟩ <;> rcases b with v|⟨l,rfl,rfl⟩
  · exact reflect (rel u d) (rel v e) cmp
  · exact (missesMarker (rel u d) _ cmp).elim
  · exact (terminal (rel v e) (fun _ : Fin 1 => leaf C) (by decide)
      (into (EJPrelude.markerMin _) cmp)).elim
  exact planReflect he cmp

theorem ready {x : Bi} {f : Nat → Bi} (a : Mode x f) (d : Nat) :
    after hit D (real (f d)) ∧ ¬ E (Small.path 1 0 1) (real (f d)) := by
  rcases a with u|⟨k,rfl,rfl⟩
  · exact terminalAfter (marked (rel u d)) (terminal (rel u d))
  exact planAfter _ _

#print axioms reverse
end TreeThree.EKTwo
