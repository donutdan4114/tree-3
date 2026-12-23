import TreeThree.EJPreludeMarker

/-! Reflection for the binary list. A nonempty continuation must use
the target continuation branch. A final item can match any remaining
marker, including one farther down that branch. -/
namespace TreeThree.EJPrelude
open NativeBranches FundingShapes
open OpeningAD (Matches)

theorem markerMatch {k : Nat} {ys : List Nat} (cmp : Enters (M k) (pack ys)) :
    ∃ j : Fin ys.length, k ≤ ys.get j := by
  induction ys with
  | nil => exact (EChain.blue_not_stem _ 0 cmp).elim
  | cons y ys ih =>
    rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    rcases twoCases i with rfl|rfl
    · exact ⟨(0 : Fin (ys.length+1)),markerOrder (l:=y) dive⟩
    obtain ⟨j,h⟩ := ih dive
    exact ⟨j.succ,h⟩

private theorem consMatch {x y : Nat} {xs ys : List Nat} (le : x ≤ y)
    (tail : Matches (· ≤ ·) xs ys) : Matches (· ≤ ·) (x::xs) (y::ys) := by
  obtain ⟨f,inj,into⟩ := tail
  let g : Fin (xs.length+1) → Fin (ys.length+1) := Fin.cases 0 (fun i => (f i).succ)
  refine ⟨g,?_,?_⟩
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · exact fun _ => rfl
    · exact fun h => ((f b).succ_ne_zero h.symm).elim
    · exact fun h => ((f a).succ_ne_zero h).elim
    exact fun h => congrArg Fin.succ (inj a b (Fin.succ_inj.mp h))
  · intro i
    exact Fin.cases le into i

private theorem skipMatch {xs ys : List Nat} (y : Nat) (h : Matches (· ≤ ·) xs ys) :
    Matches (· ≤ ·) xs (y::ys) := by
  obtain ⟨f,inj,into⟩ := h
  exact ⟨fun i => (f i).succ, fun i j eq => inj i j (Fin.succ_inj.mp eq), into⟩

private theorem lastMatch {x : Nat} {ys : List Nat} (cmp : Enters (pack [x]) (pack ys)) :
    Matches (· ≤ ·) [x] ys := by
  have first : Enters (M x) (pack [x]) := (constructorLaw ..).mpr (.inr ⟨0,EChain.self _⟩)
  obtain ⟨a⟩ := (NativeBranches.exact ..).mp first
  obtain ⟨b⟩ := (NativeBranches.exact ..).mp cmp
  obtain ⟨j,h⟩ := markerMatch (k:=x) (ys:=ys) ((NativeBranches.exact ..).mpr ⟨b.comp a⟩)
  refine ⟨fun _ => j,fun i j _ => Subsingleton.elim (α:=Fin 1) i j,?_⟩
  intro i
  rw [show i = (0 : Fin 1) from Subsingleton.elim (α:=Fin 1) _ _]
  exact h

theorem packMatch {xs ys : List Nat} (cmp : Enters (pack xs) (pack ys)) :
    Matches (· ≤ ·) xs ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨Fin.elim0,fun i => i.elim0, fun i => i.elim0⟩
    | cons x xs =>
      obtain ⟨i,_⟩ := forcedDive _ _ _ _ (by decide : 0 < 2) cmp
      exact i.elim0
  | cons y ys ih =>
    match xs with
    | [] => exact ⟨Fin.elim0,fun i => i.elim0, fun i => i.elim0⟩
    | [x] => exact lastMatch cmp
    | x::z::zs =>
      rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,into⟩|⟨i,dive⟩
      · have cont : f 1 = 1 := by
          rcases twoCases (f 1) with h|h
          · have bad := into 1
            rw [h] at bad
            exact (noMarker (by decide : 1 < 2) y bad).elim
          exact h
        have head : f 0 = 0 := (twoCases _).resolve_right
          (fun e => (by decide : (0 : Fin 2) ≠ 1) (inj _ _ (e.trans cont.symm)))
        have a := into 0
        have b := into 1
        rw [head] at a
        rw [cont] at b
        exact consMatch (markerOrder a) (ih b)
      rcases twoCases i with rfl|rfl
      · exact (noMarker (by decide : 1 < 2) y dive).elim
      exact skipMatch y (ih dive)

#print axioms markerMatch
#print axioms packMatch
end TreeThree.EJPrelude
