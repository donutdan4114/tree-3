import TreeThree.ElevenReplayCode

/-! Once the first three-sided move has been played, three separate
sides carrying its marker would admit the earlier move. Two swaps
suffice to put all marker occurrences in the first two positions. -/
namespace TreeThree.Eleven
open TreeResearch NativeBranches FundingShapes EJ
open Small (E)
open Shift (Payload)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter frameMatch main)
open MarkedNext (Wide SameTree)

variable {p Y T U : Small.Bi} {w M X A D V : Bi} {t n m : Nat}
  {us : Fin n → Bi} {vs : Fin m → Bi}

namespace Pack

variable {hs : Fin 3 → Bi}

def marker (hs : Fin 3 → Bi) := graft C hs

theorem markerClear (c : ∀ i, ¬Has (hs i)) : ¬Has (marker hs) := by
  intro h
  obtain ⟨j,b⟩ := hasNode.mp h
  exact c j b

theorem markerSize (s : Payload w) (hs : Fin 3 → Bi) :
    (marker hs).nodes.length + 4 = (frame (unary B w) hs).nodes.length := by
  rw [marker,GoucherSize.sizeGraft,T5.frameSize s.size]
  omega

theorem third (miss : ¬Fits hs us) {i j k : Fin n}
    (i0 : Enters (marker hs) (us i)) (j0 : Enters (marker hs) (us j))
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) : ¬ Enters (marker hs) (us k) := by
  intro k0
  let f : Fin 3 → Fin n := Fin.cases i (Fin.cases j (fun _ => k))
  have cases3 : ∀ u : Fin 3, u=0 ∨ u=1 ∨ u=2 := by decide
  apply miss
  refine ⟨f,?_,?_⟩
  · intro x y eq
    rcases cases3 x with rfl|rfl|rfl <;> rcases cases3 y with rfl|rfl|rfl
    · rfl
    · exact (a eq).elim
    · exact (b eq).elim
    · exact (a eq.symm).elim
    · rfl
    · exact (c eq).elim
    · exact (b eq.symm).elim
    · exact (c eq.symm).elim
    rfl
  intro x
  apply into (rootChild (a:=hs) x)
  rcases cases3 x with rfl|rfl|rfl
  · exact i0
  · exact j0
  exact k0

theorem reorder {xs : Fin (n+2) → Bi} (miss : ¬ Fits hs xs) :
    ∃ f : Equiv.Perm (Fin (n+2)), ∀ i : Fin n, ¬ Enters (marker hs) (xs (f i.succ.succ)) := by
  by_cases first : ∃ i, Enters (marker hs) (xs i)
  · obtain ⟨a,h⟩ := first
    let u := Equiv.swap (0 : Fin (n+2)) a
    have one : Enters (marker hs) (xs (u 0)) := by
      rw [show u 0 = a from Equiv.swap_apply_left _ _]
      exact h
    by_cases next : ∃ b, b ≠ 0 ∧ Enters (marker hs) (xs (u b))
    · obtain ⟨b,d,two⟩ := next
      let v := Equiv.swap (1 : Fin (n+2)) b
      have zero : (0 : Fin (n+2)) ≠ 1 := by
        intro eq
        exact (Fin.succ_ne_zero (0 : Fin (n+1))) eq.symm
      have l : v 0 = 0 := Equiv.swap_apply_of_ne_of_ne zero (Ne.symm d)
      have r : v 1 = b := Equiv.swap_apply_left _ _
      refine ⟨v.trans u,?_⟩
      intro j
      have x : 0 ≠ v j.succ.succ := by
        intro eq
        exact j.succ.succ_ne_zero (v.injective (eq.symm.trans l.symm))
      have y : b ≠ v j.succ.succ := by
        intro eq
        have ex : j.succ.succ = Fin.succ 0 := v.injective (eq.symm.trans r.symm)
        exact j.succ_ne_zero (Fin.succ_inj.mp ex)
      exact third miss one two (u.injective.ne (Ne.symm d))
        (u.injective.ne x) (u.injective.ne y)
    exact ⟨u,fun i h => next ⟨_,i.succ.succ_ne_zero,h⟩⟩
  exact ⟨Equiv.refl _,fun _ h => first ⟨_,h⟩⟩

theorem chooseRow (w : Bi) (big : 3 ≤ n) (c : ∀ i, ¬Has (us i))
    (miss : ¬ Fits hs us) :
    ∃ f : Row (marker hs), Enters (f.old w) (frame (unary B w) us) ∧
      Enters (frame (unary B w) us) (f.old w) := by
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
  rw [Nat.add_comm 2 m] at eq
  subst n
  obtain ⟨f,free⟩ := reorder miss
  let row : Row (marker hs) :=
    ⟨m,us (f 0),us (f 1),fun i => us (f i.succ.succ),c _,c _,fun _ => c _,free⟩
  have eq (i) : arms row.x (arms row.y row.xs) i = us (f i) := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  refine ⟨row,?_,?_⟩
  · apply frameEnter
    exact ⟨f,f.injective,fun i => by rw [eq]; exact EChain.self _⟩
  apply frameEnter
  exact ⟨f.symm,f.symm.injective,fun i => by rw [eq,f.apply_symm_apply]; exact EChain.self _⟩

theorem choose (r : Shift.Order p Y w) (h : Wide p Y w T)
    (miss : ¬E (real (frame (unary B w) hs)) T) :
    ∃ f : Row (marker hs), SameTree (f.old w) T := by
  obtain ⟨n,xs,c,big,eq⟩ := MarkedNext.wideCases r h
  have no : ¬ Fits hs xs := fun e => miss (ProfileTrees.law.trans
    ((NativeBranches.exact ..).mp (frameEnter e _)) eq.1)
  obtain ⟨f,a,b⟩ := chooseRow w big c no
  exact ⟨f,ProfileTrees.law.trans ((NativeBranches.exact ..).mp a) eq.1,
    ProfileTrees.law.trans eq.2 ((NativeBranches.exact ..).mp b)⟩

#print axioms choose
end Pack
end TreeThree.Eleven
