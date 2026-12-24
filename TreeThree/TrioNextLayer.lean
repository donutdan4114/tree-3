import TreeThree.TrioNextSplit

/-! Neither a maximum nor an optimality hypothesis is needed to
check the cut condition. It is enough to inspect one cost layer. -/
namespace TreeThree.TrioNext
open TreeResearch GlobalExchange
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three pair triple)
open Profile (Present)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail ys : List Trio} {t b k n j r : Nat} {P : Trio → Prop}

theorem lowerWide (pr : Prunable P b) (a : P x) (w : Wide (k+2) x)
    (pos : 1 ≤ k) (lo : 2*k+7 ≤ j) (hi : j ≤ cost x) :
    ∃ y, P y ∧ Wide (k+2) y ∧ cost y = j ∧ Match y x := by
  obtain ⟨d,_,h,ok⟩ := pr x a
  obtain ⟨i,l,ne,u,v⟩ := w
  let m (r) := if r=i ∨ r=l then k+2 else d r
  have limits (r) : d r ≤ m r ∧ m r ≤ (x r).n := by
    have := h r
    unfold m
    split
    · rename_i e
      rcases e with rfl|rfl <;> omega
    omega
  have sum : m 0 + m 1 + m 2 ≤ j := by
    have a := h 0
    have c := h 1
    have e := h 2
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) l with rfl|rfl|rfl <;>
      simp [m] <;> omega
  obtain ⟨y,h',e,f⟩ := interpolate m
    (fun r => ⟨(h r).1.trans (limits r).1,(limits r).2⟩) sum hi
  exact ⟨y,ok y (fun r => ⟨(limits r).1.trans (h' r).1,(h' r).2⟩),
    ⟨i,l,ne,by simpa [m] using (h' i).1,by simpa [m] using (h' l).1⟩,e,f⟩

theorem paidIff (pr : Prunable P b) (pos : 1 ≤ k) (lo : 2*k+7 ≤ t+pre.length) :
    Paid k t P pre ↔ ∀ x, Large k P pre x → cost x ≠ t+pre.length := by
  refine ⟨fun h x m => (h x m.1 m.2).ne,?_⟩
  intro h x a w
  by_contra! high
  obtain ⟨y,p,r,u,e⟩ := lowerWide pr a.1 w pos lo high
  exact h y ⟨⟨p,fun z m f => a.2 z m (law.trans f e)⟩,r⟩ u

#print axioms paidIff
end TreeThree.TrioNext
