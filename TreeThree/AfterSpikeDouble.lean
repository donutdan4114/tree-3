import TreeThree.AfterSpikeSpec
import TreeThree.AfterSpikeLift

/-! Lift the identity first with Y and then with K. The first
lift avoids K, so it can be used in every child of the second. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open RayShape (up node)
open StarWarm (J noSmall)
open Inside (Safe)
open PairStart (dd ff)
open AfterSpikeCode (Input)
open AfterSpikeLift (Facts)
variable {n : Nat}

theorem yLift (hn : 5 ≤ n) :
    ∃ f : Tree 1 → Tree 1,
      (∀ T, Input n (dd (n+1)) T → Facts n (J (n+1)) (T.n + 2*(n+4)+2) (f T)) ∧
      (∀ T V, Input n (dd (n+1)) T → Input n (dd (n+1)) V → E (f T) (f V) → E T V) := by
  have h := Inside.Clear.least hn
  have safe : Safe n (J (n+1)) := ⟨h.1,h.2.1⟩
  have good (T) (u : Input n (J (n+1)) T) :
      Safe n T ∧ ¬ E (J (n+1)) T ∧ T.n ≤ 1*T.n+0 := by
    have a := Inside.Clear.small u.2.2 u.1
    exact ⟨⟨a.1,a.2.1⟩,u.2.2,by omega⟩
  obtain ⟨f,ok,back⟩ := AfterSpikeLift.lift (f:=id) (P:=J (n+1)) (c:=1) (s:=0)
    hn safe (ProfileTrees.law.refl _) good (fun _ _ _ _ e => e)
  refine ⟨f,?_,back⟩
  intro T t
  have m := ok T t
  have eq : 1*(T.n-1)+(n+2)*0+2*(J (n+1)).n+3 = T.n+2*(n+4)+2 := by
    have pos := T.nonempty
    rw [UnaryWarm.jSize]
    omega
  rw [eq] at m
  exact m

theorem kSafe (hn : 5 ≤ n) : Safe n (ff (n+1)) := by
  have h := (PairStart.first (by omega : 6 ≤ n+1)).2.1
  have sz := (PairStart.small (n+1)).2.1
  have ranks := Inside.markerSizes n
  refine ⟨h.1.2,?_⟩
  rintro (e|e|e)
  · exact OneSpare.noTwo (by simp) (StarWarm.smallNo (by simp; omega)) e
  · exact noSmall (by omega) e
  exact noSmall (by omega) e

theorem doubleCase (hn : 5 ≤ n) : Nonempty (Encoder n (up (dd (n+1)))) := by
  obtain ⟨f,h,back⟩ := yLift hn
  have k := (PairStart.first (by omega : 6 ≤ n+1)).2.1
  have sz := (PairStart.small (n+1)).2.1
  have good (T) (t : Input n (dd (n+1)) T) :
      Safe n (f T) ∧ ¬ E (ff (n+1)) (f T) ∧ (f T).n ≤ 1*T.n+(2*(n+4)+2) := by
    have v := h T t
    have ne : ¬ E (ff (n+1)) (J (n+1)) := noSmall (by rw [UnaryWarm.jSize]; omega)
    refine ⟨v.safe,v.avoids k.1.1 ne,?_⟩
    have := v.price
    omega
  obtain ⟨g,ok,read⟩ := AfterSpikeLift.lift (f:=f) (P:=dd (n+1)) (c:=1)
    (s:=2*(n+4)+2) hn (kSafe hn) k.1.1 good back
  refine ⟨⟨g,?_,fun T V _ t _ v => read T V t v⟩⟩
  intro T _ t
  have v := ok T t
  refine ⟨v.safe,v.big,v.price.trans ?_⟩
  rw [sz]
  have pos := T.nonempty
  have gap : T.n-1+1=T.n := Nat.sub_add_cancel pos
  nlinarith

#print axioms yLift
#print axioms kSafe
#print axioms doubleCase
end TreeThree.AfterSpike
end
