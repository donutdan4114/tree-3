import TreeThree.TrioRow

/-! Select the row using containment of the two non-fixed sides. -/
namespace TreeThree.Trio
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open T5 (frame arms high)
open EightCover (two)
open MixedOrder (Fits frameEnter frameMatch)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total matchRoot upGreen highGreen highSize)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open Phase (Best)

variable {w A D X Y Z : Bi} {T U V : Small.Bi} {a b : Fin 3 → Bi}
  {t k j n : Nat} {xs : List Small.Bi}

theorem placeBoth (p : Plain a) {i j : Fin 3} (ne : i ≠ j)
    (u : Enters A (a i)) (v : Enters D (a j)) : Fits (low A D) a := by
  obtain ⟨k,l,r⟩ := (by decide : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j) i j
  let f : Fin 3 → Fin 3 := Fin.cases k (Fin.cases i (fun _ => j))
  have cs : ∀ z : Fin 3, z=0 ∨ z=1 ∨ z=2 := by decide
  refine ⟨f,?_,?_⟩
  · intro x y eq
    rcases cs x with rfl|rfl|rfl <;> rcases cs y with rfl|rfl|rfl
    · rfl
    · exact (l eq).elim
    · exact (r eq).elim
    · exact (l eq.symm).elim
    · rfl
    · exact (ne eq).elim
    · exact (r eq.symm).elim
    · exact (ne eq.symm).elim
    rfl
  intro z
  rcases cs z with rfl|rfl|rfl
  · exact DModel.green (p k)
  · exact u
  exact v

theorem chooseRow (g : Triple w T) (avoid : ¬ E (real (root w (low A D))) T) :
    ∃ x : Row A D, SameTree (root w x.old) T := by
  obtain ⟨u,p,eq⟩ := g
  by_cases a : ∃ i, Enters A (u i)
  · obtain ⟨i,h⟩ := a
    by_cases d : ∃ j, Enters D (u j)
    · obtain ⟨j,k⟩ := d
      have same {i j} (e : Enters A (u i)) (f : Enters D (u j)) : i=j := by
        by_contra ne
        exact avoid (ProfileTrees.law.trans
          ((NativeBranches.exact ..).mp (frameEnter (placeBoth p ne e f) _)) eq.1)
      obtain rfl := same h k
      let σ := Equiv.swap (0 : Fin 3) i
      let v (j : Fin 2) := u (σ j.succ)
      have zero : σ 0 = i := Equiv.swap_apply_left _ _
      have miss (j : Fin 2) : σ j.succ ≠ i :=
        fun e => j.succ_ne_zero (σ.injective (e.trans zero.symm))
      let x : Row A D := .both (u i) v (p _) (fun _ => p _) h k
        (fun j e => miss j (same e k)) (fun j e => miss j (same h e).symm)
      have ident (z) : x.old z = u (σ z) := by
        cases z using Fin.cases with
        | zero => rw [zero]; rfl
        | succ => rfl
      have f : Fits x.old u := ⟨σ,σ.injective,fun z => by rw [ident]; exact EChain.self _⟩
      have r : Fits u x.old :=
        ⟨σ.symm,σ.symm.injective,fun z => by rw [ident,σ.apply_symm_apply]; exact EChain.self _⟩
      exact ⟨x,ProfileTrees.law.trans ((NativeBranches.exact ..).mp (frameEnter f _)) eq.1,
        ProfileTrees.law.trans eq.2 ((NativeBranches.exact ..).mp (frameEnter r _))⟩
    exact ⟨.right u p (fun j e => d ⟨j,e⟩),eq⟩
  exact ⟨.left u p (fun i e => a ⟨i,e⟩),eq⟩

#print axioms chooseRow

end TreeThree.Trio
