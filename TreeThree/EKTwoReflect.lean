import TreeThree.EKTwoModel
import TreeThree.ELOneReflect

/-! A terminal package cannot match a step at its root. A step has
one marked continuation. The other arms can be arbitrary unmarked
trees, since the marked arm must match its counterpart. -/
namespace TreeThree.EKTwo
open NativeBranches FundingShapes EJ ELOne
open EChain (Obj raw amt)
open EFunded (Eligible)
open Small (E hit)

theorem reflect {s x t y : Bi} (a : Spine s x) (b : Spine t y)
    (cmp : Enters x y) : Enters s t := by
  induction b generalizing s x with
  | bottom us e =>
    cases a with
    | bottom ts d => exact topMatch cmp
    | step i h u =>
      rcases (constructorLaw ..).mp cmp with ⟨_,f,_,hit⟩|⟨j,dive⟩
      · exact (inside u us e (f i) (hit i)).elim
      exact (inside (.step i h u) us e j dive).elim
  | @step n xs ys i rest z ih =>
    have side (j) (ne : j ≠ i) := (rest j ne).2
    have dive {s x : Bi} (a : Spine s x) (j) (e : Enters x (ys j)) :
        Enters s (graft C xs) := by
      by_cases eq : j = i
      · subst j
        exact into (ih a e) (rootChild i)
      exact (side j eq (into (marked a) e)).elim
    cases a with
    | bottom ts d =>
      rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨j,e⟩
      · exact (noBottom side ts d f inj hit).elim
      exact dive (.bottom ts d) j e
    | @step m as bs k h u =>
      rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨j,e⟩
      · have pin := force side hit (marked u)
        apply (constructorLaw ..).mpr
        refine .inl ⟨rfl,f,inj,?_⟩
        intro j
        by_cases eq : j = k
        · subst j
          rw [pin]
          exact ih u (pin ▸ hit k)
        have ne : f j ≠ i := fun e => eq (inj _ _ (e.trans pin.symm))
        rw [(h j eq).1,(rest _ ne).1]
        exact hit j
      exact dive (.step k h u) j e

theorem missesMarker {s x : Bi} (a : Spine s x) (k : Nat) : ¬ Enters x (EJPrelude.M k) := by
  intro cmp
  obtain ⟨n,ts,d,e⟩ := contains a
  exact EJPrelude.noMarker (by omega : 1 < n+(4+d)) k (into e cmp)

#print axioms reflect
end TreeThree.EKTwo
