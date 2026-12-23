import TreeThree.DPreludeFan
import TreeThree.DModel

/-! The rows for the fifth turn work with either shape of size-four tag.
Every root has one tag and some smaller side trees. -/
namespace TreeThree.T5
open NativeBranches FundingShapes
open DPrelude (Tiny green)
open EJPrelude (M)
open OpeningAD (first second)
open Small (E)

def Good (a t : Bi) := ¬ Enters first t ∧ ¬ Enters second t ∧ ¬ Enters (unary B a) t

structure Setup (p q : Small.Bi) (a z y : Bi) : Prop where
  avoid : E (real (unary B a)) p
  require : E q (real z)
  size : z.nodes.length = 4
  long : (unary B y).nodes.length = 5
  tag : Good a z
  extra : Good a (unary B y)
  contains : Enters z (unary B y)
  blue : EJ.Has z
  forbidden : 4 ≤ (unary B a).nodes.length

variable {p q : Small.Bi} {a z y T : Bi} {m n : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}

theorem Good.node {cs : Fin n → Bi} (h : ∀ i, Good a (cs i)) : Good a (graft C cs) := by
  have block {r} {us : Fin r → Bi} (no : ∀ i, ¬ Enters (graft B us) (cs i)) :
      ¬ Enters (graft B us) (graft C cs) := by
    intro e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    exact no i dive
  exact ⟨block (fun i => (h i).1),block (fun i => (h i).2.1),block (fun i => (h i).2.2)⟩

theorem Good.tiny (s : Setup p q a z y) (h : Tiny T) : Good a T := by
  have lim : DModel.Limited T := by
    cases h with
    | blue => exact DModel.limitedTag (k:=0) (by decide)
    | stem k low =>
      exact DModel.limitedGreen (EChain.blue_not_stem _ k)
    | marked => exact DModel.limitedTag (k:=1) (by decide)
  refine ⟨lim.1,lim.2.1,?_⟩
  intro e
  have le := s.forbidden.trans ((EChain.mono e).trans h.size)
  omega

theorem readyAt (s : Setup p q a z y) (h : Good a T) (sub : Enters z T) :
    DGoal.Eligible p (real T) ∧ E q (real T) := by
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp (EJ.into s.blue sub)
  refine ⟨⟨(EJPrelude.after_iff _).mpr ⟨⟨f.f (0 : Fin 1),f.label (0 : Fin 1)⟩,h.1,h.2.1⟩,?_⟩,?_⟩
  · obtain ⟨u⟩ := s.avoid
    rintro ⟨v⟩
    exact h.2.2 ((NativeBranches.exact ..).mpr ⟨v.comp u⟩)
  obtain ⟨u⟩ := s.require
  obtain ⟨v⟩ := (NativeBranches.exact ..).mp sub
  exact ⟨v.comp u⟩

def arms (z : Bi) (xs : Fin n → Bi) : Fin (n+1) → Bi := Fin.cases z xs

def frame (z : Bi) (xs : Fin n → Bi) := graft C (arms z xs)

@[simp] theorem main (z : Bi) (xs : Fin n → Bi) : arms z xs 0 = z := rfl
@[simp] theorem slot (z : Bi) (xs : Fin n → Bi) (i : Fin n) : arms z xs i.succ = xs i := rfl

theorem frameGood (s : Setup p q a z y) (ok : ∀ i, Tiny (xs i)) :
    Good a (frame z xs) ∧ Enters z (frame z xs) := by
  refine ⟨Good.node (cs:=arms z xs) ?_,EJ.rootChild (a:=arms z xs) 0⟩
  intro i
  cases i using Fin.cases with
  | zero => exact s.tag
  | succ j => exact Good.tiny s (ok j)

theorem frameSize (h : z.nodes.length = 4) (xs : Fin n → Bi) :
    (frame z xs).nodes.length = 5 + ((List.finRange n).map fun i => (xs i).nodes.length).sum := by
  rw [frame,GoucherSize.sizeGraft]
  simp [List.finRange,List.ofFn_succ,h,Function.comp_def]
  omega

theorem small (h : z.nodes.length = 4) (ok : ∀ i, Tiny (xs i)) (i : Fin (n+1)) :
    (arms z xs i).nodes.length ≤ 4 := by
  cases i using Fin.cases with
  | zero => exact h.le
  | succ j => exact Nat.le.step (ok j).size

theorem noExtra (s : Setup p q a z y) (ok : ∀ i, Tiny (xs i)) :
    ¬ Enters (unary B y) (frame z xs) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
  · contradiction
  have le := (EChain.mono dive).trans (small s.size ok i)
  exact Nat.not_succ_le_self 4 (s.long.ge.trans le)

theorem unarySize (X : Bi) : (unary C X).nodes.length = X.nodes.length + 1 := by
  rw [unary,GoucherSize.sizeGraft]
  simp [List.finRange,List.ofFn_succ]
  omega

def high (z : Bi) := unary C (unary C z)

theorem noHigh (h : z.nodes.length = 4) (ok : ∀ i, Tiny (xs i)) :
    ¬ Enters (high z) (frame z xs) := by
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨_,f,_,sub⟩|⟨i,dive⟩
  · have le : (unary C z).nodes.length ≤ 4 :=
      (EChain.mono (sub 0)).trans (small h ok (f 0))
    rw [unarySize,h] at le
    omega
  have le : (high z).nodes.length ≤ 4 := (EChain.mono dive).trans (small h ok i)
  rw [high,unarySize,unarySize,h] at le
  omega

theorem frameMatch (sz : z.nodes.length = 4) (ok : ∀ i, Tiny (ys i))
    (cmp : Enters (frame z xs) (frame z ys)) :
    ∃ f : Fin n → Fin m, (∀ i j, f i=f j → i=j) ∧ ∀ i, Enters (xs i) (ys (f i)) := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · have fixed : f 0 = 0 := by
      have e := sub 0
      cases h : f 0 using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [h,main,slot] at e
        have le := (EChain.mono e).trans (ok j).size
        rw [sz] at le
        omega
    have into (i : Fin n) : ∃ j : Fin m, f i.succ = j.succ := by
      cases h : f i.succ using Fin.cases with
      | zero => exact (i.succ_ne_zero (inj _ _ (h.trans fixed.symm))).elim
      | succ j => exact ⟨j,rfl⟩
    let g (i : Fin n) := (into i).choose
    refine ⟨g,?_,?_⟩
    · intro i j e
      exact Fin.succ_inj.mp (inj _ _ ((into i).choose_spec.trans
        ((congrArg Fin.succ e).trans (into j).choose_spec.symm)))
    intro i
    have t := sub i.succ
    rw [slot,(into i).choose_spec,slot] at t
    exact t
  have le := (EChain.mono dive).trans (small sz ok i)
  change (frame z xs).nodes.length ≤ 4 at le
  rw [frameSize sz] at le
  omega

end TreeThree.T5
