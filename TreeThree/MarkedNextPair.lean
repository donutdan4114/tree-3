import TreeThree.MarkedNext
import TreeThree.NineMixMatch
import TreeThree.NinePurePrefix

/-! In the complex game, a third arm must be green and excludes
every additional occurrence of blue. The other moves have exactly
two sides, of which at least one is green. -/
namespace TreeThree.MarkedNext
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (Outside Inside peak peakSpec Affordable)
open Small (E)
open Shift (Payload Clean)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter frameMatch main)

variable {p Y T U : Small.Bi} {w z X A D : Bi} {t n m : Nat}
  {xs : Fin n → Bi} {ys : Fin m → Bi}

open NineMix (blueMatch blueEnter)
variable {F V W Z : Bi}

def duo (w X V : Bi) := frame (unary B w) (EightCover.two X V)
def three (w : Bi) := frame (unary B w) (Greens.gs 3)
def Narrow (w : Bi) (T : Small.Bi) := ¬ E (real (three w)) T
abbrev Double (p Y : Small.Bi) (w : Bi) := Inside (Complex p Y w) (Narrow w)
abbrev Wide (p Y : Small.Bi) (w : Bi) := Outside (Complex p Y w) (Narrow w)

theorem duoSize (s : Payload w) (X V : Bi) :
    (duo w X V).nodes.length = 5 + (X.nodes.length + V.nodes.length) := by
  rw [duo,T5.frameSize s.size]
  simp [EightCover.two,List.finRange,List.ofFn_succ]
  rfl

theorem threeSize (s : Payload w) : (real (three w)).n = 8 := by
  change (three w).nodes.length = 8
  rw [three,T5.frameSize s.size]
  rfl

theorem duoEnter (w : Bi) (a : Enters X Z) (b : Enters V W) :
    Enters (duo w X V) (duo w Z W) :=
  blueEnter (xs:=fun _ : Fin 1 => V) (ys:=fun _ : Fin 1 => W)
    _ a ⟨id,Function.injective_id,fun _ => b⟩

theorem duoOrder (s : Payload w) (b : Has X) (c : Clean Z) (d : ¬ Has W)
    (e : Enters (duo w X V) (duo w Z W)) : Enters X Z ∧ Enters V W := by
  obtain ⟨a,_,_,sub⟩ := blueMatch s b (.inl c) (xs:=fun _ : Fin 1 => V)
    (ys:=fun _ : Fin 1 => W) (fun _ => d) e
  exact ⟨a,sub 0⟩

theorem duoClear (c : Clean X) (d : ¬ Has V) : ∀ i, Clean (EightCover.two X V i) := by
  intro i
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact c
  exact Eight.Multi.greenClean d

theorem duoValid (r : Shift.Order p Y w) (c : Clean X) (d : ¬ Has V) :
    Double p Y w (real (duo w X V)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · by_cases b : Has X
    · exact TwinRows.valid r (.side (fun _ : Fin 1 => V) (fun _ => d) (by decide) X b c)
    apply TwinRows.valid r (.plain (EightCover.two X V) _)
    intro i
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact b
    exact d
  · intro miss
    obtain ⟨i,a⟩ : ∃ i, Enters (leaf i) X := by
      by_cases b : Has X
      · exact ⟨B,b⟩
      exact ⟨C,DModel.green b⟩
    exact miss i ((NativeBranches.exact ..).mp (duoEnter w a (DModel.green d)))
  intro e
  have le : 3 ≤ 2 := (frameMatch (xs:=Greens.gs 3) (ys:=EightCover.two X V) r.payload.size
    (fun i => (duoClear c d i).avoid r.payload) ((NativeBranches.exact ..).mpr e)).le
  contradiction

theorem wideValid (r : Shift.Order p Y w) (clear : ∀ i, ¬ Has (xs i)) (le : 3 ≤ n) :
    Wide p Y w (real (frame (unary B w) xs)) := by
  obtain ⟨i,h⟩ := MarkedNext.two (by omega : 2 ≤ n) (xs:=xs) (fun j _ => clear j) w
  refine ⟨⟨TwinRows.valid r (.plain xs clear),fun miss =>
    miss i ((NativeBranches.exact ..).mp h)⟩,fun miss => miss ?_⟩
  exact (NativeBranches.exact ..).mp (frameEnter
    (xs:=Greens.gs 3) ⟨Fin.castLE le,fun _ _ h => Fin.ext (congrArg (Fin.val (n:=n)) h),
      fun i => DModel.green (clear _)⟩ _)


theorem complexCases (r : Shift.Order p Y w) (h : Complex p Y w T) :
    (∃ n, ∃ us : Fin n → Bi, (∀ i, ¬ Has (us i)) ∧ 2 ≤ n ∧
      SameTree (frame (unary B w) us) T) ∨
    ∃ X V, Has X ∧ Clean X ∧ ¬ Has V ∧ SameTree (duo w X V) T := by
  obtain ⟨j,hit⟩ := witness h.2
  have ok := h.1.1.1.1.1.1.1.1
  obtain ⟨u,e⟩ := TwinRows.classify r h.1
  have eq : SameTree (TwinRows.code w u) T :=
    ⟨ProfileTrees.law.trans ((NativeBranches.exact ..).mp e.1) (DModel.original ok).2,
      ProfileTrees.law.trans (DModel.original ok).1 ((NativeBranches.exact ..).mp e.2)⟩
  have cmp := (NativeBranches.exact ..).mpr (ProfileTrees.law.trans hit eq.2)
  cases u with
  | root => exact (MixedOrder.larger r.payload.size _ cmp).elim
  | plain us clear =>
    exact .inl ⟨_,us,clear,(frameMatch r.payload.size (EightGreen.noTag clear) cmp).le,eq⟩
  | @side n us clear few X b c =>
    have le : 2 ≤ n+1 := (ShiftOrder.single r.payload (c.avoid r.payload) clear cmp).le
    have one : n=1 := by omega
    subst n
    have d : SameTree (frame (unary B w) (arms X us)) T := eq
    rw [Nine.unit us] at d
    exact .inr ⟨X,us 0,b,c,clear 0,d⟩

theorem duoCases (r : Shift.Order p Y w) (h : Double p Y w T) :
    ∃ X V, Clean X ∧ ¬ Has V ∧ SameTree (duo w X V) T := by
  rcases complexCases r h.1 with ⟨n,us,clear,le,e⟩|⟨X,V,_,c,d,e⟩
  · have few : n=2 := by
      by_contra ne
      exact (wideValid r clear (by omega)).2 (fun hit => h.2 (ProfileTrees.law.trans hit e.1))
    subst n
    have eq : us = EightCover.two (us 0) (us 1) := by
      funext i
      rcases EJPrelude.twoCases i with rfl|rfl <;> rfl
    rw [eq] at e
    exact ⟨us 0,us 1,Eight.Multi.greenClean (clear 0),clear 1,e⟩
  exact ⟨X,V,c,d,e⟩

#print axioms duoValid
#print axioms wideValid
#print axioms complexCases
#print axioms duoCases
end TreeThree.MarkedNext
