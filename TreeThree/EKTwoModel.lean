import TreeThree.ELOneShape

/-! Extend the L₁ packages by allowing arbitrary unmarked side trees along
a stem. A package is needed only where no child contains 1(0,1).
This works as long as 1(0,1(0,1)) is excluded. -/
namespace TreeThree.EKTwo
open NativeBranches FundingShapes EJ ELOne
open EChain (Obj raw amt)
open EFunded (Eligible)
open Small (E hit)

def P := OpeningFour.four .bent 1 0 1 1
def excluded := fork C (leaf B) banned
def Clear (X : Bi) := ¬ Enters excluded X

theorem clear {T : Small.Bi} (h : Eligible P T) :
    Clear (raw (EChain.view (BinaryNative.top T))) := by
  have fit : E P (real excluded) := by
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  intro cmp
  obtain ⟨f⟩ := fit
  obtain ⟨g⟩ := (EChain.original h.1).2
  obtain ⟨k⟩ := (NativeBranches.exact ..).mp cmp
  exact h.2 ⟨g.comp (k.comp f)⟩

theorem sides {n : Nat} {xs : Fin n → Bi} (ok : Clear (graft C xs))
    {i : Fin n} (hi : Enters banned (xs i)) (j : Fin n) (ne : j ≠ i) : ¬ Has (xs j) := by
  intro z
  apply ok
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,fun t => if t.val=0 then j else i,?_,?_⟩
  · intro r s
    rcases EJPrelude.twoCases r with rfl|rfl <;> rcases EJPrelude.twoCases s with rfl|rfl <;>
      simp [ne,Ne.symm ne]
  intro r
  rcases EJPrelude.twoCases r with rfl|rfl
  · exact z
  exact hi

inductive Spine : Bi → Bi → Prop where
  | bottom {n : Nat} (ts : Fin n → Record) (d : Nat) :
      Spine (Plan.mixed ts).orig (graft C (topKids ts d))
  | step {n : Nat} {xs ys : Fin n → Bi} (i : Fin n)
      (others : ∀ j, j ≠ i → xs j = ys j ∧ ¬ Has (ys j))
      (next : Spine (xs i) (ys i)) :
      Spine (graft C xs) (graft C ys)

theorem contains {x y : Bi} (h : Spine x y) :
    ∃ n, ∃ ts : Fin n → Record, ∃ d, Enters (graft C (topKids ts d)) y := by
  induction h with
  | bottom ts d => exact ⟨_,ts,d,EChain.self _⟩
  | step i _ _ ih =>
    obtain ⟨n,ts,d,cmp⟩ := ih
    exact ⟨n,ts,d,into cmp (rootChild i)⟩

theorem marked {x y : Bi} (h : Spine x y) : Has y := by
  obtain ⟨n,ts,d,cmp⟩ := contains h
  exact into (hasTop ts d) cmp

theorem inside {x y : Bi} (h : Spine x y) {m : Nat} (ts : Fin m → Record) (d : Nat)
    (i : Fin (m+(4+d))) : ¬ Enters y (topKids ts d i) := by
  intro e
  obtain ⟨n,us,b,cmp⟩ := contains h
  cases i using Fin.addCases with
  | left i =>
    rw [topKids,join_left] at e
    exact missesRecord us b (ts i) (into cmp e)
  | right i =>
    rw [topKids,join_right] at e
    exact notLeaf (into cmp e)

theorem force {m n : Nat} {xs : Fin m → Bi} {ys : Fin n → Bi}
    {i : Fin n} (h : ∀ j, j ≠ i → ¬ Has (ys j))
    {f : Fin m → Fin n} (hit : ∀ j, Enters (xs j) (ys (f j))) {j : Fin m}
    (a : Has (xs j)) : f j = i := by
  by_contra ne
  exact h _ ne (into a (hit j))

theorem noBottom {m n : Nat} {ys : Fin n → Bi} {i : Fin n}
    (h : ∀ j, j ≠ i → ¬ Has (ys j)) (ts : Fin m → Record) (d : Nat)
    (f : Fin (m+(4+d)) → Fin n) (inj : ∀ j k, f j = f k → j=k)
    (hit : ∀ j, Enters (topKids ts d j) (ys (f j))) : False := by
  have full (j : Fin (4+d)) : f (Fin.natAdd m j) = i := by
    apply force h hit
    rw [topKids,join_right]
    exact EChain.self _
  have e := congrArg Fin.val (inj _ _ ((full ⟨0,by omega⟩).trans (full ⟨1,by omega⟩).symm))
  simp at e

end TreeThree.EKTwo
