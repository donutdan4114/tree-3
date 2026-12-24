import TreeThree.EightChainDefs

/-! With a blue side present, each pure companion is a single green
leaf. A longer companion would realize the forbidden B,GG forest. -/
namespace TreeThree.EightChain
open NativeBranches FundingShapes EJ
open MixedOrder (Fits frameEnter)
open T5 (frame arms)
open Greens (gs)
open EightCover (two)
open Small (E)
open DModel (raw view)

variable {p Y T : Small.Bi} {w z X A : Bi} {n : Nat} {xs : Fin n → Bi}

private theorem singleton (clear : ¬ Has X) (ban : ¬ Enters (unary C (leaf C)) X) :
    Same (leaf C) X := by
  have g := DModel.limitedGreen clear
  have a : ¬ E OpeningHC.D.1 (real X) := by
    intro e
    apply g.1
    apply (NativeBranches.exact ..).mpr
    apply ProfileTrees.law.trans _ e
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  have b : ¬ E OpeningHC.D.2 (real X) := by
    intro e
    apply g.2.1
    apply (NativeBranches.exact ..).mpr
    apply ProfileTrees.law.trans _ e
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  obtain ⟨u,m,k,_⟩ := DModel.general a b
  have fromX := (NativeBranches.exact ..).mpr m
  have toX := (NativeBranches.exact ..).mpr k
  have no : ¬ Has (raw u) := fun e => clear (into e toX)
  cases u with
  | bare => exact (no (EChain.self _)).elim
  | blue => exact (no (hasRoot _)).elim
  | @one r ys =>
    cases r with
    | zero =>
      have eq : raw (.one ys) = leaf C := congrArg (graft C) (funext fun j => j.elim0)
      rw [eq] at fromX
      exact ⟨DModel.green clear,fromX⟩
    | succ r =>
      have free : ¬ Has (raw (ys 0)) :=
        fun e => no (into e (rootChild (a:=fun i => raw (ys i)) 0))
      exact (ban (into (SevenArms.rise (xs:=fun i => raw (ys i)) (i:=0)
        (DModel.green free)) toX)).elim

private theorem companions (clear : ∀ i, ¬ Has (xs i)) (blue : Has A)
    (ban : ¬ Fits (two (leaf B) (unary C (leaf C))) (arms A xs)) (z : Bi) :
    Same (frame z (arms A (gs n))) (frame z (arms A xs)) := by
  have small (j : Fin n) : Same (leaf C) (xs j) := by
    apply singleton (clear j)
    intro e
    apply ban
    let f : Fin 2 → Fin (n+1) := fun i => if i=0 then 0 else j.succ
    refine ⟨f,?_,?_⟩
    · intro a b eq
      rcases EJPrelude.twoCases a with rfl|rfl <;> rcases EJPrelude.twoCases b with rfl|rfl
      · rfl
      · exact (j.succ_ne_zero eq.symm).elim
      · exact (j.succ_ne_zero eq).elim
      rfl
    intro i
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact blue
    exact e
  exact ⟨frameEnter (MixedOrder.add ⟨id,Function.injective_id,fun j => (small j).1⟩ A) z,
    frameEnter (MixedOrder.add ⟨id,Function.injective_id,fun j => (small j).2⟩ A) z⟩

theorem classify (r : Shift.Order p Y w) (h : Remain p Y w T) :
    ∃ i : Item w, Same i.before (raw (view T)) := by
  have ban {n : Nat} {xs : Fin n → Bi} (e : Same (frame (unary B w) xs) (raw (view T))) :
      ¬ Fits (two (leaf B) (unary C (leaf C))) xs := by
    intro cmp
    have em := (NativeBranches.exact ..).mp (into (frameEnter cmp _) e.1)
    exact h.2 (ProfileTrees.law.trans em (DModel.original h.1.1.1.1.1).2)
  rcases ShiftClass.classify r h.1 with ⟨clear,_⟩|⟨u,e⟩
  · exact ⟨.low _ (DModel.mark h.1.1.1.1.1) clear,EChain.self _,EChain.self _⟩
  cases u with
  | root => exact ⟨.bare,e⟩
  | @plain n xs clear =>
    cases n with
    | zero =>
      have eq : xs = gs 0 := funext fun j => j.elim0
      subst xs
      exact ⟨.empty,e⟩
    | succ n =>
      cases n with
      | zero =>
        have eq : xs = fun _ : Fin 1 => xs 0 :=
          funext fun j => congrArg xs (Subsingleton.elim (α:=Fin 1) j 0)
        rw [Shift.shape,if_neg (by decide),eq] at e
        exact ⟨.single _ (clear 0),e⟩
      | succ n => exact ⟨.many xs clear (by omega),e⟩
  | @twin n xs clear =>
    have b : Has (unary B w) := hasRoot _
    have d := companions clear b (ban e) (unary B w)
    exact ⟨.blue _ b (.inr rfl) n,into d.1 e.1,into e.2 d.2⟩
  | @side n xs clear X blue clean =>
    have d := companions clear blue (ban e) (unary B w)
    exact ⟨.blue X blue (.inl clean) n,into d.1 e.1,into e.2 d.2⟩

#print axioms classify
end TreeThree.EightChain
