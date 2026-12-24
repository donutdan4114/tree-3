import TreeThree.TwinFinal
import TreeThree.T5Wide

/-! Inside the marked block, a pair of small obstructions detects
exactly the moves with at least two arms beside the fixed tag. -/
namespace TreeThree.MarkedNext
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (Outside Inside peak peakSpec Affordable)
open Small (E)
open Shift (Payload Clean)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter frameMatch main)

variable {p Y T U : Small.Bi} {w z X A D : Bi} {t n m : Nat}
  {xs : Fin n → Bi} {ys : Fin m → Bi}

abbrev Game (p Y : Small.Bi) (w : Bi) :=
  Outside (NineQuad.Remain p Y w .twin) (TwinRows.Inside w)

def test (w : Bi) (i : Fin 2) := frame (unary B w) (EightCover.two (leaf i) (leaf C))

def Short (w : Bi) (T : Small.Bi) := ∀ i : Fin 2, ¬ E (real (test w i)) T

abbrev Simple (p Y : Small.Bi) (w : Bi) := Inside (Game p Y w) (Short w)
abbrev Complex (p Y : Small.Bi) (w : Bi) := Outside (Game p Y w) (Short w)

def SameTree (X : Bi) (T : Small.Bi) := E (real X) T ∧ E T (real X)

theorem ideal (w : Bi) (T U : Small.Bi) (e : E T U) (h : Short w U) : Short w T :=
  fun i d => h i (ProfileTrees.law.trans d e)

theorem testSize (s : Payload w) (i : Fin 2) : (real (test w i)).n = 7 := by
  change (test w i).nodes.length = 7
  rw [test,T5.frameSize s.size]
  rcases OpeningMark.bit i with rfl|rfl <;> rfl

theorem witness (h : ¬ Short w T) : ∃ i, E (real (test w i)) T := by
  classical
  simpa only [Short,not_forall,not_not] using h

theorem root (r : Shift.Order p Y w) : Simple p Y w (real (unary B w)) := by
  refine ⟨TwinRows.valid r .root,fun i e => ?_⟩
  have le := ProfileTrees.mono e
  rw [testSize r.payload] at le
  exact absurd (le.trans r.payload.size.le) (by decide : ¬ 7 ≤ 4)

theorem single (r : Shift.Order p Y w) : Simple p Y w (real (unary C (unary B w))) := by
  have ok := TwinRows.valid r (.plain (fun _ : Fin 0 => leaf C) (fun _ => Eight.green))
  rw [TwinRows.code,frame,Nine.zero] at ok
  refine ⟨ok,fun i e => ?_⟩
  have le := ProfileTrees.mono e
  rw [testSize r.payload] at le
  change 7 ≤ (unary C (unary B w)).nodes.length at le
  rw [T5.unarySize,r.payload.size] at le
  contradiction

theorem side (r : Shift.Order p Y w) (c : Clean X) :
    Simple p Y w (real (pair (unary B w) X)) := by
  constructor
  · by_cases b : Has X
    · have ok := TwinRows.valid r (.side (fun _ : Fin 0 => leaf C)
        (fun _ => Eight.green) (by decide) X b c)
      rw [TwinRows.code,Nine.zero] at ok
      exact ok
    exact TwinRows.valid r (.plain (fun _ : Fin 1 => X) (fun _ => b))
  intro i e
  have le : 2 ≤ 1 := (frameMatch (xs:=EightCover.two (leaf i) (leaf C))
    (ys:=fun _ : Fin 1 => X) r.payload.size (fun _ => c.avoid r.payload)
    ((NativeBranches.exact ..).mpr e)).le
  contradiction

theorem classify (r : Shift.Order p Y w) (h : Game p Y w T) :
    SameTree (unary B w) T ∨ ∃ n, ∃ us : Fin n → Bi, (∀ i, Clean (us i)) ∧
      (∀ i, 1 ≤ i.val → ¬ Has (us i)) ∧ SameTree (frame (unary B w) us) T := by
  obtain ⟨u,eq⟩ := TwinRows.classify r h
  have ok := h.1.1.1.1.1.1.1
  have iso : SameTree (TwinRows.code w u) T :=
    ⟨ProfileTrees.law.trans ((NativeBranches.exact ..).mp eq.1) (DModel.original ok).2,
      ProfileTrees.law.trans (DModel.original ok).1 ((NativeBranches.exact ..).mp eq.2)⟩
  cases u with
  | root => exact .inl iso
  | plain us clear =>
    exact .inr ⟨_,us,fun i => Eight.Multi.greenClean (clear i),fun i _ => clear i,iso⟩
  | side us clear _ X b c =>
    refine .inr ⟨_,arms X us,?_,?_,iso⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact c
      | succ j => exact Eight.Multi.greenClean (clear j)
    intro i ne
    cases i using Fin.cases with
    | zero => exact (Nat.not_succ_le_zero _ ne).elim
    | succ j => exact clear j

theorem two (wide : 2 ≤ n) (clear : ∀ i, 1 ≤ i.val → ¬ Has (xs i)) (w : Bi) :
    ∃ j, Enters (test w j) (frame (unary B w) xs) := by
  obtain ⟨j,e⟩ : ∃ j, Enters (leaf j) (xs (Fin.castLE wide 0)) := by
    by_cases b : Has (xs (Fin.castLE wide 0))
    · exact ⟨B,b⟩
    exact ⟨C,DModel.green b⟩
  refine ⟨j,frameEnter ⟨Fin.castLE wide,?_,?_⟩ _⟩
  · exact fun _ _ h => Fin.ext (congrArg (Fin.val (n:=n)) h)
  intro i
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact e
  exact DModel.green (clear _ (Nat.le_refl 1))

theorem simpleCases (r : Shift.Order p Y w) (h : Simple p Y w T) :
    SameTree (unary B w) T ∨ SameTree (unary C (unary B w)) T ∨
      ∃ X, Clean X ∧ SameTree (pair (unary B w) X) T := by
  rcases classify r h.1 with e|⟨n,us,c,clear,e⟩
  · exact .inl e
  right
  cases n with
  | zero =>
    rw [frame,Nine.zero] at e
    exact .inl e
  | succ n =>
    cases n with
    | zero =>
      rw [Nine.unit us] at e
      exact .inr ⟨_,c 0,e⟩
    | succ n =>
      obtain ⟨j,hit⟩ := two (by omega) clear w
      exact (h.2 j (ProfileTrees.law.trans ((NativeBranches.exact ..).mp hit) e.1)).elim

#print axioms root
#print axioms single
#print axioms side
#print axioms classify
#print axioms simpleCases
end TreeThree.MarkedNext
