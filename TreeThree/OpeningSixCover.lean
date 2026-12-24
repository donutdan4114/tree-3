import TreeThree.OpeningSixLower

/-! Full Three openings with just six immediate extensions. -/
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

theorem oneSlot (e : Match z w) (c : cost w = cost z+1) :
    ∃ i B, Ext (z i) B ∧ shape (put z i B) = shape w := by
  obtain ⟨g,inj,h⟩ := e
  obtain ⟨i,hi⟩ : ∃ i, (z i).n < (w (g i)).n := by
    by_contra! le
    let p := Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩
    have sum : (∑ i, (w (p i)).n) ≤ ∑ i, (z i).n :=
      Finset.sum_le_sum (fun i _ => le i)
    rw [Second.sumPerm w p] at sum
    have bound : cost w ≤ cost z := by
      simpa [Fin.sum_univ_succ,cost,Nat.add_assoc] using sum
    omega
  have f : Match (put z i (w (g i))) w := by
    refine ⟨g,inj,?_⟩
    intro l
    by_cases a : l=i
    · subst l
      simpa only [put,if_true] using ProfileTrees.law.refl (w (g i))
    simpa only [put,if_neg a] using h l
  have le := TrioNext.mono f
  have eq := put_cost (x:=z) (i:=i) (A:=w (g i))
  exact ⟨i,w (g i),⟨h i,by omega⟩,shapeEq.mpr ⟨f,reverseMatch f (by omega)⟩⟩

def stars (a b : Nat) : Trio := ![bush a,bush a,bush b]

variable {a d : Nat}
theorem starsCost : cost (stars a d) = 3+2*a+d := by
  simp [stars,cost,RayShape.bushSize]
  omega

theorem starsThree (h : 2 ≤ a) (g : 2 ≤ d) : Three (stars a d) := by
  intro i
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl <;>
    simp [stars,RayShape.bushSize] <;> omega

theorem swap (B : Tree 1) :
    shape (put (stars a d) 0 B) = shape (put (stars a d) 1 B) := by
  have f : Match (put (stars a d) 0 B) (put (stars a d) 1 B) := by
    let p := Equiv.swap (0 : Fin 3) 1
    refine ⟨p,p.injective,?_⟩
    intro k
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) k with rfl|rfl|rfl <;>
      simp [put,stars,p,Equiv.swap_apply_def] <;> exact ProfileTrees.law.refl _
  exact shapeEq.mpr ⟨f,reverseMatch f (by simp [cost,put,stars,Nat.add_comm])⟩

theorem change (a : Ext (z i) A) (b : Ext (z i) B) (e : E A B) :
    shape (put z i A) = shape (put z i B) := by
  have f := Second.putMap z i e
  have s := put_cost (x:=z) (i:=i) (A:=A)
  have r := put_cost (x:=z) (i:=i) (A:=B)
  exact shapeEq.mpr ⟨f,reverseMatch f (by have := a.2; have := b.2; omega)⟩

#print axioms oneSlot
end TreeThree.OpeningSix
end
