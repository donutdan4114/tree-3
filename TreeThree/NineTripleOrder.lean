import TreeThree.NineTripleDefs

/-! The cost of protecting a short forest is at most two vertices.
The long code has unchanged size. Comparing a short code with a long
one forces all its original arms to be green leaves. -/
namespace TreeThree.NineTriple
open NativeBranches FundingShapes EJ
open T5 (frame arms)
open Greens (gs)
open DPrelude (green)
open Shift (Payload)
open EightChain (plus plusSub plusSize plusReflect plusStem plusClear)
open EightGreen (shortMatch noTag toTag)
open MixedOrder (Fits frameEnter frameMatch larger main)
open Nine (Allowed)

variable {w X A D : Bi} {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}

theorem wideSize (p : Payload w) (big : 3 ≤ n) :
    (frame (unary B w) (wide n)).nodes.length = 5 + n := by
  rw [T5.frameSize p.size]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil,Function.comp_apply,
    Nat.add_zero]
  change 5 + ((green (n-3)).nodes.length + (1+1)) = _
  rw [green,EChain.stemSize]
  omega

theorem leafSize (p : Payload w) (n : Nat) :
    (frame (unary B w) (gs n)).nodes.length = 5 + n := by
  rw [T5.frameSize p.size]
  simp [gs,show (leaf C).nodes.length=1 from rfl,List.map_const']

theorem cost (xs : Fin n → Bi) (l : List (Fin n)) :
    (l.map fun i => (protect xs i).nodes.length).sum ≤
      (l.map fun i => (xs i).nodes.length).sum + l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    have h : (plus (xs i)).nodes.length ≤ (xs i).nodes.length+1 := by
      by_cases b : Has (xs i)
      · rw [plusBlue b]
        omega
      exact (plusSize b).le
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    change (plus (xs i)).nodes.length + _ ≤ _
    omega

theorem fee (p : Payload w) (i : Item w) :
    i.after.nodes.length ≤ i.before.nodes.length + 2 := by
  cases i with
  | low => rw [Item.before,Item.after,T5.unarySize]; omega
  | root => exact Nat.le_add_right _ _
  | @short n xs few =>
    rw [Item.before,Item.after,T5.frameSize p.size,T5.frameSize p.size]
    have h := cost xs (List.finRange n)
    rw [List.length_finRange] at h
    omega
  | many n big =>
    rw [Item.before,Item.after,wideSize p big,leafSize p]
    omega

theorem valid {p Y : Small.Bi} (r : Shift.Order p Y w) (i : Item w) :
    Allowed p Y w (real i.after) := by
  cases i with
  | low _ b c =>
    exact ⟨ShiftGood.unitLow r c b,fun e => (EightChain.safeFree
      ((ShiftGood.unitClean c).avoid r.payload)).1 ((NativeBranches.exact ..).mpr e)⟩
  | root => exact ⟨ShiftGood.valid r .root,fun e =>
      larger r.payload.size _ ((NativeBranches.exact ..).mpr e)⟩
  | short _ _ _ ok => exact ok r
  | many n => exact NineTime.pure r (wideClear n)

theorem plusAll (X : Bi) : Enters X (plus X) := by
  by_cases b : Has X
  · rw [plusBlue b]
    exact EChain.self _
  exact plusSub b

theorem cancelBlue (b : Has A) (e : Enters A (plus D)) : Enters A D := by
  by_cases d : Has D
  · rwa [plusBlue d] at e
  exact (plusClear d (into b e)).elim

theorem cancel (e : Enters (plus A) (plus D)) : Enters A D := by
  by_cases b : Has A
  · exact cancelBlue b (into (plusAll _) e)
  by_cases d : Has D
  · rw [plusBlue d] at e
    exact into (plusAll _) e
  exact plusReflect b d e

theorem lowShort (b : Has A) (e : Enters (unary C A) (frame X (protect xs))) :
    Enters A (frame X xs) := by
  have one : ∃ i, Enters A (arms X (protect xs) i) := by
    rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨i,dive⟩
    · exact ⟨f 0,sub 0⟩
    exact ⟨i,into (SevenArms.up _) dive⟩
  obtain ⟨i,h⟩ := one
  cases i using Fin.cases with
  | zero => exact into h (main _)
  | succ j => exact into (cancelBlue (D:=xs j) b h) (rootChild (a:=arms X xs) j.succ)

theorem leafOfPath {k : Nat} (e : Enters (plus A) (green k)) : Enters A (leaf C) := by
  have c : ¬ Has A := fun b => EChain.blue_not_stem _ k (into b (into (plusAll A) e))
  exact plusStem c k e

theorem shortWide (few : n ≤ 2) (big : 3 ≤ m) (f : Fits (protect xs) (wide m)) :
    Fits xs (gs m) := by
  obtain ⟨u,_,e⟩ := f
  have le : n ≤ m := by omega
  refine ⟨Fin.castLE le,fun _ _ h => Fin.ext (congrArg (Fin.val (n:=m)) h),?_⟩
  intro i
  have t := e i
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) (u i) with a|a|a <;> rw [a] at t
  · exact leafOfPath (k:=m-3) t
  all_goals exact into (plusAll _) t

theorem reflect (p : Payload w) {i j : Item w} (cmp : Enters i.after j.after) :
    Enters i.before j.before := by
  cases i with
  | low X b =>
    cases j with
    | low => exact GreensOrder.cancelUnary cmp
    | root => exact into (SevenArms.up X) cmp
    | short => exact lowShort b cmp
    | many m => exact into (toTag b (wideClear m) cmp) (main _)
  | root =>
    cases j with
    | low _ _ c => exact ((ShiftGood.unitClean c).avoid p cmp).elim
    | root => exact cmp
    | short | many => exact main _
  | @short n xs few =>
    cases j with
    | low _ _ c => exact ((ShiftGood.unitClean c).avoid p (into (main _) cmp)).elim
    | root => exact (larger p.size _ cmp).elim
    | short ys _ lim =>
      obtain ⟨f,inj,h⟩ := shortMatch p.size lim cmp
      apply frameEnter
      exact ⟨f,inj,fun i => cancel (h i)⟩
    | many m big =>
      exact frameEnter (shortWide few big (frameMatch p.size (noTag (wideClear m)) cmp)) _
  | many n big =>
    cases j with
    | low _ _ c => exact ((ShiftGood.unitClean c).avoid p (into (main _) cmp)).elim
    | root => exact (larger p.size _ cmp).elim
    | @short m ys few lim =>
      have : 3 ≤ m := (shortMatch p.size lim cmp).le
      omega
    | many m large =>
      have h := EChain.mono cmp
      rw [Item.after,Item.after,wideSize p big,wideSize p large] at h
      have le : n ≤ m := by omega
      apply frameEnter
      exact ⟨Fin.castLE le,fun _ _ e => Fin.ext (congrArg (Fin.val (n:=m)) e),
        fun _ => EChain.self _⟩

end TreeThree.NineTriple
