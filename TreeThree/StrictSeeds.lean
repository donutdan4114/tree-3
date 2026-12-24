import TreeThree.OneSpareBase
import TreeThree.PairStartBase

/-! The four possible minimal components in the strict pair game. -/
noncomputable section
namespace TreeThree.StrictSeeds
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip up tipIn edge chain chainSize bush bushSize)
open StarWarm (B J leaves noSmall arms graft)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioNext (Opt)
open MixOrder (Both)
open MarkedCut (mid)
open MiddleCut (Pairs)
open MiddleSingle (Large)
open PairStart (Big row aa ff dd)
open OneSpare (two sons)
variable {k n s : Nat} {T V : Tree 1} {x : Trio} {xs : List Trio}

def spike (n : Nat) := two n (chain 1)

theorem select {f : Fin (n+2) → Tree 1}
    (p : Fin (n+2) → Fin (n+2)) (inj : Function.Injective p)
    (h : E (chain 1) (f (p 0))) (sz : n+1+3 < (node f).n) :
    E (spike n) (node f) ∨ E (aa (n+1)) (node f) ∨ E (ff (n+1)) (node f) := by
  by_cases hi : 3 ≤ (f (p 0)).n
  · right
    by_cases path : E (chain 2) (f (p 0))
    · left
      apply align p inj
      intro i
      cases i using Fin.cases with
      | zero => exact path
      | succ _ => exact tipIn _
    have a := RayShape.starOf path
    have v := TrioNext.reverse a (by rw [bushSize]; omega)
    right
    apply align p inj
    intro i
    cases i using Fin.cases with
    | zero => exact ProfileTrees.law.trans (StarWarm.more (by omega)) v
    | succ _ => exact tipIn _
  have more : ∃ j, 2 ≤ (f (p (Fin.succ j))).n := by
    by_contra! none
    let e := Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩
    have small : E (node f) (J (n+1)) := by
      apply align e.symm e.symm.injective
      intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [e.symm_apply_apply]
      cases j using Fin.cases with
      | zero =>
        have z := ProfileTrees.mono h
        rw [chainSize] at z
        change E (f (p 0)) (chain 1)
        exact TrioNext.reverse h (by rw [chainSize]; omega)
      | succ j =>
        apply RayShape.one
        change (f (p j.succ)).n = 1
        have := (f (p j.succ)).nonempty
        have := none j
        omega
    have le := ProfileTrees.mono small
    rw [jSize] at le
    omega
  obtain ⟨j,m⟩ := more
  left
  let i := Fin.succ (0 : Fin (n+1))
  let e := Equiv.swap i j.succ
  have ez : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero _))
    (Ne.symm (Fin.succ_ne_zero _))
  have ei : e i = j.succ := Equiv.swap_apply_left _ _
  apply align (p ∘ e) (inj.comp e.injective)
  intro a
  cases a using Fin.cases with
  | zero =>
    simp only [Function.comp_apply,ez]
    exact h
  | succ a =>
    cases a using Fin.cases with
    | zero =>
      change E (chain 1) (f (p (e i)))
      rw [ei]
      exact edge m
    | succ _ => exact tipIn _

theorem oneOf (h : Big (n+1) T) :
    E (dd (n+1)) T ∨ E (spike n) T ∨ E (aa (n+1)) T ∨ E (ff (n+1)) T := by
  obtain ⟨d,f,l,r,c⟩ := RayShape.split T
  have base := ProfileTrees.law.trans h.1.1 l
  rcases project base with ⟨p,inj,hit⟩|⟨j,a⟩
  · have a : n+2 ≤ d := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    have z : d = n+2 := by
      by_contra q
      exact h.1.2 (ProfileTrees.law.trans (RayShape.anyBush f (by omega)) r)
    subst d
    have size := h.2
    right
    rcases select (f:=f) p inj (hit 0) (by omega) with m|m|m
    · exact .inl (ProfileTrees.law.trans m r)
    · exact .inr (.inl (ProfileTrees.law.trans m r))
    exact .inr (.inr (ProfileTrees.law.trans m r))
  left
  apply ProfileTrees.law.trans _ r
  exact align (fun _ => j) (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => a)

#print axioms select
#print axioms oneOf
end TreeThree.StrictSeeds
end
