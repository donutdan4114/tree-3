import TreeThree.DShortShape

/-! Reflect the original comparison by recovering the data arm.
A mixed source can only use the data arm. A pure source has
a long marker, forcing a long marker in the target. -/
namespace TreeThree.DShort
open NativeBranches FundingShapes EJ DModel
open EChain (tag amt)
open EJPrelude (twoCases)
open DGoal (Eligible short)
open Small (E)

private theorem noTag {n : Nat} {xs : Fin n → Bi} (mark : Has (graft C xs)) (k : Nat) :
    ¬ Enters (graft C xs) (tag k) := by
  cases k with
  | zero => exact ELOne.notLeaf
  | succ k =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨_,e⟩
    · contradiction
    exact EChain.blue_not_stem Fin.elim0 k (into mark e)

private theorem keep {y : Obj} (h : Good y) (e : Enters (tag 2) (body y)) : rank y = 2 := by
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,u⟩
  · contradiction
  rcases twoCases i with rfl|rfl
  · exact (noLong h u).elim
  change Enters (tag 2) (tag (rank y)) at u
  have le := EChain.mono u
  have := rankBounds y
  rw [EChain.tagSize,EChain.tagSize] at le
  omega

theorem extract {x y : Obj} (a : Good x) (b : Good y) (cmp : Enters (body x) (body y)) :
    Enters (data x) (data y) ∧ (rank x = 2 → rank y = 2) := by
  have left : Enters (data x) (body x) :=
    rootChild (a:=fun i : Fin 2 => if i.val=0 then data x else tag (rank x)) 0
  have right : Enters (tag (rank x)) (body x) :=
    rootChild (a:=fun i : Fin 2 => if i.val=0 then data x else tag (rank x)) 1
  refine ⟨?_,fun hi => keep b (into (by rw [hi] at right; exact right) cmp)⟩
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨i,dive⟩
  · rcases twoCases (f 0) with h|h
    · have e := hit 0
      rw [h] at e
      exact e
    have l : Enters (data x) (tag (rank y)) := by
      have e := hit 0
      rw [h] at e
      exact e
    have r : Enters (tag (rank x)) (data y) := by
      rcases twoCases (f 1) with h'|h'
      · have e := hit 1
        rw [h'] at e
        exact e
      exact absurd (inj 0 1 (h.trans h'.symm)) (by decide)
    cases x with
    | bare => exact (noLong b r).elim
    | blue => exact (noLong b r).elim
    | one xs => exact (noTag a.1 _ l).elim
  rcases twoCases i with rfl|rfl
  · exact into left dive
  exact (noTag (bodyGood a).1 _ dive).elim

theorem recover {x y : Obj} (a : Good x) (b : Good y) (cmp : Enters (body x) (body y)) :
    Enters (raw x) (raw y) := by
  obtain ⟨dat,r⟩ := extract a b cmp
  cases x with
  | bare => exact b.1
  | blue X no =>
    cases y with
    | bare => exact (ELOne.notLeaf (into (green no) dat)).elim
    | blue Y free =>
      exact (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ e => e,fun _ => dat⟩)
    | one ys => exact absurd (r rfl) (by simp [rank])
  | one xs =>
    cases y with
    | bare => exact (ELOne.notLeaf dat).elim
    | blue Y no => exact (no (into a.1 dat)).elim
    | one ys => exact dat

private theorem strip {x : Obj} (y : Bi) (d : Nat)
    (e : Enters (body x) (stem C d y)) : Enters (body x) y := by
  induction d with
  | zero => exact e
  | succ d ih =>
    rw [FundingShapes.stem] at e
    obtain ⟨_,u⟩ := forcedDive _ _ _ _ (by decide : 1 < 2) e
    exact ih u

noncomputable def code (d : Nat) (T : Small.Bi) :=
  real (stem C d (body (view T)))

theorem comparison {S T : Small.Bi} (a : Eligible short S) (b : Eligible short T) {d e : Nat}
    (cmp : E (code d S) (code e T)) : E S T := by
  have r := recover (good a) (good b) (strip _ e (into (ELOne.includeStem _ d)
    ((NativeBranches.exact ..).mpr cmp)))
  obtain ⟨u⟩ := (original a.1).1
  obtain ⟨v⟩ := (original b.1).2
  obtain ⟨w⟩ := (NativeBranches.exact ..).mp r
  exact ⟨v.comp (w.comp u)⟩

theorem works : DGoal.Works short code where
  fee T h d hd := by
    have le := fee (view T)
    unfold amt at le
    rw [DModel.size h.1] at le
    have := T.nonempty
    change amt (stem C d (body (view T))) ≤ _
    rw [ELOne.stemSize,amt]
    omega
  grow T _ d e lt _ := by
    change amt (stem C d (body (view T))) < amt (stem C e (body (view T)))
    rw [ELOne.stemSize,ELOne.stemSize]
    omega
  reflect _ a _ b _ _ _ _ := comparison a b
  good _ h d _ := by
    obtain ⟨z,s⟩ := bodyGood (good h)
    exact safe (ELOne.hasStem z d) (limitedStem s d)

#print axioms comparison
#print axioms works
end TreeThree.DShort
