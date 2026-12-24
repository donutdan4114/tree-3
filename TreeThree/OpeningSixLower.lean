import TreeThree.OpeningSixStar

/-! A sharp lower bound on the immediate extensions of a full Three
opening at a cost not divisible by three. -/
noncomputable section
namespace TreeThree.OpeningSix
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
open TrioMore (Pair Three pair triple)
open Profile (Ready Present Maxed)
open TagPeak (Lift)
open scoped Classical
variable {x y z w : Trio} {xs ys : List Trio} {t s b : Nat} {P : Trio → Prop}
variable {i j k : Fin 3} {A B : Tree 1}
open SecondLift (Ext)
open RayShape (bush tip node up chain)
open Second (Top putCancel)
variable {T : Tree 1} {n : Nat}

def Front (z : Trio) (F : Finset (Set Trio)) := Catalog (Lift Three z) F

theorem lower {F : Finset (Set Trio)} (pz : Three z) (res : cost z % 3 ≠ 0)
    (h : Front z F) : 6 ≤ F.card := by
  obtain ⟨i,top⟩ := Second.topExists z
  obtain ⟨j,lt⟩ : ∃ j, (z j).n < (z i).n := by
    by_contra! all
    have e (j) := le_antisymm (top j) (all j)
    simp only [cost,e 0,e 1,e 2] at res
    omega
  obtain ⟨f,hf,df⟩ := choices (pz i)
  obtain ⟨g,hg,dg⟩ := choices (pz j)
  let key : Fin 3 ⊕ Fin 3 → Set Trio :=
    Sum.elim (fun a => shape (put z i (f a))) (fun b => shape (put z j (g b)))
  have diff (a b) : shape (put z i (f a)) ≠ shape (put z j (g b)) := by
    intro eq
    obtain ⟨p,_,e⟩ := (shapeEq.mp eq).1
    have le := ProfileTrees.mono (e i)
    simp only [put,if_true] at le
    have := top (p i)
    have s := (hf a).2
    have r := (hg b).2
    split at le <;> omega
  have inj : Function.Injective key := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (df a b (putCancel (shapeEq.mp e).1))
    · exact (diff a b e).elim
    · exact (diff b a e.symm).elim
    exact congrArg Sum.inr (dg a b (putCancel (shapeEq.mp e).1))
  have r : Rule Three 9 := .inr ⟨rfl,rfl⟩
  have lands (a) : key a ∈ F := by
    apply (h _).mpr
    rcases a with a|a
    · exact ⟨_,SecondLift.liftAt r pz (pz i) (hf a).2 (hf a).1,rfl⟩
    exact ⟨_,SecondLift.liftAt r pz (pz j) (hg a).2 (hg a).1,rfl⟩
  have le := Fintype.card_le_of_injective (fun a => (⟨key a,lands a⟩ : ↥F))
    (fun _ _ e => inj (congrArg Subtype.val e))
  simpa using le

#print axioms lower
end TreeThree.OpeningSix
end
