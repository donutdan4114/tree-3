import MultiCode
import PairAssignments

/-! q-colour version of `PairAssignments.relatedHeader` (Claude, independent track).
The generic assignment lemmas are reused from `PairAssignments`. -/
namespace MultiAssign
open NativeBranches NativeComb CompilerMarkers PairTags MultiClassify PairContainers MultiCode NativeChildren StandardTree
open PairAssignments (Assign mapSub header)

theorem relatedHeader {J : Nat} {P : Patterns q} {s t : Point q} (large : 1≤J) (fit : Fits J P)
    (topCmp : Enters (top J P s (recCode J P s)) (top J P t (recCode J P t))) :
    colour s=colour t ∧ Nonempty (Assign (classified P s) (classified P t)
      (fun i j => Enters (entry J P s (recCode J P s) i) (entry J P t (recCode J P t) j))) := by
  let z := recCode J P t
  have rank (j : Branch t) : Ranks (ar J) (level (atChild P t (miss P t j))) (z j) := ranks large _ _
  have lo := floor P
  have safeHeader := leafSmall J (level P-2) (by omega)
  have limit (u : Point q) : (colour u).val<types q J := by
    have := (colour u).isLt; unfold types; omega
  have heads : ∀ x∈labels J P t z, ¬Enters (marker (ar J) (level P-1)) x := by
    intro x hx
    rw [←(lowerLevel P).1]
    rcases List.mem_cons.mp hx with rfl|hit
    · exact itemAvoid (by unfold ar; omega) _ _ _ safeHeader
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hit
      exact itemAvoid (by unfold ar; omega) _ _ _ (classifiedSmall rank hj)
  have sub := itemsReflect _ _ _ heads topCmp
  obtain ⟨lab,lst⟩ := header sub (by
    intro v hv e
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    have eq := (itemReflect (limit s) (tagRange P t fit j) (classifiedSmall rank hj) e).1
    have sel := (inClassified P t j).mp hj
    cases c : miss P t j with
    | none => simp [c] at sel
    | some i =>
      simp only [tag,c,typeID] at eq
      have bound : q≤q+(colour t).val*J+(index (Source P t) i).val := Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
      rw [←eq] at bound
      exact (Nat.not_le_of_lt (colour s).isLt) bound)
  exact ⟨Fin.ext (itemReflect (limit s) (limit t) safeHeader lab).1,
    mapSub ((branchesNodup t).filter _) lst⟩

#print axioms relatedHeader
end MultiAssign
