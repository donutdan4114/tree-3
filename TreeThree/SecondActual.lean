import TreeThree.SecondTen
import TreeThree.SecondMin
import TreeThree.GuardTriplePlay

/-! Recovery in every longest Three play at its compulsory start. -/
noncomputable section
namespace TreeThree.Second
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
open TrioMore (Pair Three pair triple)
open Profile (Ready Present Maxed)
open TagPeak (Lift)
open scoped Classical
variable {x y z w : Trio} {xs ys : List Trio} {t s b : Nat} {P : Trio → Prop}
variable {i j k : Fin 3} {A B : Tree 1}

theorem actual (play : Play Trio.initial xs) (ok : ∀ z ∈ xs, Three z)
    (len : xs.length = triple Trio.initial) :
    ∃ x y tail, xs = x::y::tail ∧ cost x = Trio.initial ∧ cost y = Trio.initial+1 ∧
      Profile.number Match cost xs (Trio.initial+1) = 2 ∧
      (∀ z, Three z → cost z = Trio.initial →
        (Outside Three (Trio.initial+2) xs z ↔ shape x = shape z)) ∧
      (∀ z, Three z → cost z = Trio.initial+1 →
        (Outside Three (Trio.initial+2) xs z ↔ Match x z ∨ shape y = shape z)) := by
  have long : 2 ≤ xs.length := by
    rw [len]
    exact le_trans ((show 2 ≤ 6 by decide).trans (Nat.le_add_left _ _)) GuardTriple.actual
  obtain _|⟨x,_|⟨y,tail⟩⟩ := xs
  · simp at long
  · simp at long
  have opt := TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len
  have r : Rule Three 9 := .inr ⟨rfl,rfl⟩
  exact ⟨x,y,tail,rfl,TagPeak.full r opt.maxed (.head _) (TagPeak.headReady opt),
    secondCost r opt,SecondMin.twoReady r opt,fun _ => SecondMin.root r opt,
    fun _ => shadow r opt⟩

#print axioms actual
end TreeThree.Second
end
