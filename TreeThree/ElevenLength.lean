import TreeThree.ElevenPhase
import TreeThree.QuadPhaseOptimal

/-! Exact length and contents of the quadruple phase. From turn 12
through the end of this phase only one green side can vary. -/
namespace TreeThree.Eleven
open TreeResearch GlobalExchange
open NativeBranches FundingShapes EJ
open Small (E)
open MarkedNext (Wide SameTree)
open T5 (arms frame)
open Greens (gs)
open Phase (Best)

variable {p Y T U V : Small.Bi} {w : Bi} {xs ys : List Small.Bi} {t n : Nat}

open GoucherRuns (weak)
open QuadPhase (Free triples)

theorem highLower (r : Shift.Order p Y w) :
    2 + weak 3 ≤ peak 10 (high p Y w) := by
  obtain ⟨pre,ok,low,all⟩ := warm r
  exact low.trans ((peakSpec ..).2 _ ok (fun _ m =>
    ⟨(all _ m).1,fun miss => miss (all _ m).2⟩))

theorem highShape (r : Shift.Order p Y w) {rest}
    (opt : Best 10 (Wide p Y w) ((T::U::xs)++rest))
    (best : Best 10 (high p Y w) (T::U::xs)) :
    SameTree (blades w 5) T ∧ SameTree (Target w) U ∧ TreeLegal 12 xs ∧
      ∀ V ∈ xs, Free w V := by
  have ten := Tenth.first r opt
  obtain ⟨v,ys,eq,h⟩ := next r opt
  have same : U = v := (List.cons.inj eq).1
  subst v
  refine ⟨ten,h,best.1.2.2.2.2,?_⟩
  intro V m
  obtain ⟨a,b⟩ := best.2.1 V (.tail _ (.tail _ m))
  have q := afterLeaves r a (fun e =>
    best.1.2.1 _ (.tail _ m) (ProfileTrees.law.trans ten.2 e))
  exact ⟨q.resolve_left (fun l => b (noSmall r.payload l)),
    fun e => best.1.2.2.2.1 _ m (ProfileTrees.law.trans h.2 e)⟩

theorem two (r : Shift.Order p Y w) (best : Best 10 (high p Y w) xs) :
    ∃ T U rest, xs=T::U::rest := by
  have h := highLower r
  rw [←best.2.2] at h
  match xs with
  | [] | [_] => simp at h <;> omega
  | _::_::_ => exact ⟨_,_,_,rfl⟩

theorem highLength (r : Shift.Order p Y w) : peak 10 (high p Y w) = 2 + weak 3 := by
  obtain ⟨moves,opt⟩ := (peakSpec 10 (Wide p Y w)).1
  obtain ⟨pre,tail,rfl,a,_⟩ := cut r opt
  obtain ⟨T,U,xs,rfl⟩ := two r a
  obtain ⟨_,_,ok,all⟩ := highShape r opt a
  have h := (peakSpec 12 (Free w)).2 xs ok all
  rw [QuadPhase.twelve r.payload] at h
  have low := highLower r
  have eq := a.2.2
  simp only [List.length_cons] at eq
  omega

noncomputable def length := 2 + weak 3 + triples (7 + weak 3)

theorem wideLength (r : Shift.Order p Y w) : peak 10 (Wide p Y w) = length := by
  have f := GlobalExchange.factor _ _ (ideal w) (affordable r)
  change peak 10 (Wide p Y w) = peak 10 (high p Y w) +
    peak (10 + peak 10 (high p Y w)) (Inside (Wide p Y w) (low w)) at f
  rw [f,highLength r,inside r,←Nat.add_assoc 10 2,QuadPhase.shifted r.payload]
  rfl

theorem forest : GreenForests.value 5 = 2 + weak 3 + triples (7 + weak 3) := by
  rw [←GreenForests.tenth NineClocks.chains,wideLength NineClocks.chains]
  rfl

theorem sequence (r : Shift.Order p Y w) (opt : Best 10 (Wide p Y w) xs) :
    ∃ T U quads trios, xs = T :: U :: (quads ++ trios) ∧
      SameTree (blades w 5) T ∧ SameTree (Target w) U ∧
      Best 12 (Free w) quads ∧ Best (12 + weak 3) (Triple w) trios := by
  obtain ⟨pre,tail,rfl,a,b⟩ := cut r opt
  obtain ⟨T,U,us,rfl⟩ := two r a
  obtain ⟨ten,h,ok,all⟩ := highShape r opt a
  have len := a.2.2
  rw [highLength r,←Nat.add_assoc 10 2] at b
  rw [highLength r,List.length_cons,List.length_cons] at len
  refine ⟨T,U,us,tail,rfl,ten,h,⟨ok,all,?_⟩,b⟩
  rw [QuadPhase.twelve r.payload]
  omega

#print axioms highLength
#print axioms forest
#print axioms sequence
end TreeThree.Eleven
