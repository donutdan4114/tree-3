import TreeThree.Classes

/-! Delete the first coordinate in which the new tuple falls short
of the pivot. The deleted coordinate and its value fit in one of
exactly a.sum slots. -/
namespace TreeThree.Classes
open TreeResearch

def defect : List Nat → List Nat → Cell
  | a::as, x::xs =>
    if x < a then ⟨x,xs⟩ else ⟨a + (defect as xs).id, x::(defect as xs).vec⟩
  | _,_ => ⟨0,[]⟩

theorem defect_ok {a x : List Nat} (len : a.length = x.length)
    (fail : ¬CombReplay.fits a x) :
    (defect a x).id < a.sum ∧ (defect a x).vec.length + 1 = a.length ∧
    (defect a x).vec.sum ≤ x.sum := by
  induction a generalizing x with
  | nil => cases x <;> simp_all [CombReplay.fits]
  | cons a as ih =>
    cases x with
    | nil => simp at len
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      by_cases h : x < a
      · simp only [defect, if_pos h, List.sum_cons, List.length_cons]
        omega
      · have aux := ih len (fun bad => fail ⟨by omega, bad⟩)
        simp only [defect, if_neg h, List.sum_cons, List.length_cons]
        omega

theorem defect_reflect {a x y : List Nat} (lx : a.length = x.length)
    (ly : a.length = y.length) (fx : ¬CombReplay.fits a x)
    (fy : ¬CombReplay.fits a y) (cmp : below (defect a x) (defect a y)) :
    CombReplay.fits x y := by
  induction a generalizing x y with
  | nil => cases x <;> simp [CombReplay.fits] at lx fx
  | cons a as ih =>
    cases x with
    | nil => simp at lx
    | cons x xs =>
      cases y with
      | nil => simp at ly
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at lx ly
        by_cases hx : x < a <;> by_cases hy : y < a <;>
          simp only [below, defect, hx, hy, ↓reduceIte, CombReplay.fits] at cmp
        · exact ⟨by omega,cmp.2⟩
        · omega
        · omega
        · exact ⟨cmp.2.1, ih lx ly (fun bad => fx ⟨by omega,bad⟩)
            (fun bad => fy ⟨by omega,bad⟩) ⟨by omega, cmp.2.2⟩⟩

end TreeThree.Classes
