import MultiAssign

/-! q-colour version of `PairReflection` (Claude, independent track). -/

namespace MultiReflection
open NativeBranches NativeComb CompilerMarkers PairTags MultiClassify PairContainers MultiCode NativeChildren StandardTree
open PairAssignments (Assign Mem padAssign)

private theorem replacementEq {J : Nat} (P : Patterns q) {a b : Fin q}
    (i : StandardTree.Branch (P a)) (j : StandardTree.Branch (P b)) (col : a=b)
    (tagEq : typeID q J a (index _ i).val=typeID q J b (index _ j).val) :
    replace P a i=replace P b j := by
  subst b
  have eq := BinaryClassification.indexInj _ (Nat.add_left_cancel tagEq)
  rw [eq]

theorem classCompare {J : Nat} (large : 1≤J) {P : Patterns q} (fit : Fits J P)
    {s t : Point q} (col : colour s=colour t) {i : StandardTree.Branch s} {j : StandardTree.Branch t}
    (hi : i∈classified P s) (hj : j∈classified P t)
    (e : Enters (entry J P s (recCode J P s) i) (entry J P t (recCode J P t) j)) :
    atChild P s (miss P s i)=atChild P t (miss P t j) ∧
    Enters (recCode J P s i) (recCode J P t j) := by
  have h (k : StandardTree.Branch t) : Ranks (ar J) (level (atChild P t (miss P t k))) (recCode J P t k) :=
    ranks large _ _
  obtain ⟨types,payload⟩ := itemReflect (tagRange P s fit i) (tagRange P t fit j) (classifiedSmall h hj) e
  refine ⟨?_,payload⟩
  have markedI := (inClassified P s i).mp hi
  have markedJ := (inClassified P t j).mp hj
  cases a : miss P s i with
  | none => simp [a] at markedI
  | some ri =>
    cases b : miss P t j with
    | none => simp [b] at markedJ
    | some rj =>
      apply replacementEq P ri rj col (J:=J)
      simpa only [tag,a,b] using types

private theorem fuse {P : Patterns q} {s t : Point q} {R : StandardTree.Branch s → StandardTree.Branch t → Prop}
    (A : Assign (classified P s) (classified P t) R) (B : Assign (regular P s) (regular P t) R) :
    ∃ g : StandardTree.Branch s → StandardTree.Branch t, (∀ i j, g i=g j → i=j) ∧ ∀ i, R i (g i) := by
  classical
  have other (i : StandardTree.Branch s) (ni : i∉classified P s) : i∈regular P s := by
    rw [inClassified] at ni; rw [inRegular]; cases h : miss P s i <;> simp_all
  let g (i : StandardTree.Branch s) := if h : i∈classified P s then (A.f ⟨i,h⟩).val else (B.f ⟨i,other i h⟩).val
  have disjoint (i : Mem (classified P t)) (j : Mem (regular P t)) : i.val≠j.val := by
    intro eq; have a := (inClassified P t _).mp i.property
    rw [eq,(inRegular P t _).mp j.property] at a; contradiction
  refine ⟨g,?_,?_⟩
  · intro i j eq
    unfold g at eq
    split at eq <;> split at eq
    · exact congrArg Subtype.val (A.inj _ _ (Subtype.ext eq))
    · exact (disjoint _ _ eq).elim
    · exact (disjoint _ _ eq.symm).elim
    · exact congrArg Subtype.val (B.inj _ _ (Subtype.ext eq))
  · intro i; unfold g; split
    · rename_i yes; exact A.compare ⟨i,yes⟩
    · rename_i no; exact B.compare ⟨i,other i no⟩

private theorem regularSub {J : Nat} {P : Patterns q} {s : Point q} {i : StandardTree.Branch s}
    (h : i∈regular P s) : recCode J P s i=enc J P (pointAt s i) := by
  simp only [recCode,(inRegular _ _ _).mp h,atChild]

/-- Reflection quantifies over every pair of native pointed trees avoiding
both patterns, including root matches, every permutation of children and dives. -/
theorem reflects {J : Nat} (large : 1≤J) (P : Patterns q) (pureP : Pure P) (fit : Fits J P)
    (s t : Point q) (hs : Avoid P s) (ht : Avoid P t) (cmp : Enters (enc J P s) (enc J P t)) : Below s t := by
  let z := recCode J P s
  let v := recCode J P t
  have src (i : StandardTree.Branch s) : Ranks (ar J) (level (atChild P s (miss P s i))) (z i) := ranks large _ _
  have dst (j : StandardTree.Branch t) : Ranks (ar J) (level (atChild P t (miss P t j))) (v j) := ranks large _ _
  rw [unfoldCode J P s,unfoldCode J P t] at cmp
  rcases slotReflect (r:=J) (bar:=marker (ar J) (level P)) (by omega) (fun i => (sideRank src i).1)
    (topSafe large dst) cmp with ⟨topCmp,g,inj,slots⟩|⟨j,dive⟩
  · obtain ⟨col,⟨mapClass⟩⟩ := MultiAssign.relatedHeader large fit topCmp
    obtain ⟨mapReg⟩ := padAssign (Nat.le_of_lt (slotLimit pureP fit hs)) ((branchesNodup t).filter _)
      z v (marker (ar J) (level P)) (by
        intro i hi e
        have limit := embSize e
        change (recCode J P s i).nodes.length≤_ at limit
        rw [regularSub hi] at limit; exact Nat.not_lt_of_ge limit (markerSmaller large P (pointAt s i)))
      g inj slots
    let R (i : StandardTree.Branch s) (j : StandardTree.Branch t) := Below (pointAt s i) (pointAt t j)
    have ca : Assign (classified P s) (classified P t) R := {
      f := mapClass.f, inj := mapClass.inj
      compare := by
        intro i
        let j := mapClass.f i
        obtain ⟨ps,payload⟩ := classCompare large fit col i.property j.property (mapClass.compare i)
        have avoidJ := childAvoid ht j.val
        rw [←ps] at avoidJ
        change Enters (enc J _ _) (enc J _ _) at payload
        rw [←ps] at payload
        exact reflects large _ (childPure pureP s i) (childFits fit s i) _ _ (childAvoid hs i) avoidJ payload }
    have ra : Assign (regular P s) (regular P t) R := {
      f := mapReg.f, inj := mapReg.inj
      compare := by
        intro i; let j := mapReg.f i
        have payload := mapReg.compare i
        change Enters (recCode J P s i) (recCode J P t j) at payload
        rw [regularSub i.property,regularSub j.property] at payload
        exact reflects large P pureP fit _ _ (downward hs _) (downward ht _) payload }
    obtain ⟨f,inject,sub⟩ := fuse ca ra
    exact glue col f inject sub
  · change Enters (build J P s z) (side J P t v j) at dive
    rw [←unfoldCode] at dive
    unfold side at dive; split at dive
    · rename_i h
      let k := (regular P t).get ⟨j.val,h⟩
      change Enters (enc J P s) (recCode J P t k) at dive
      rw [regularSub ((regular P t).get_mem _)] at dive
      exact (nativeMatchOrDive ..).mpr (Or.inr ⟨k,reflects large P pureP fit s (pointAt t k) hs (downward ht _) dive⟩)
    · exact (Nat.not_lt_of_ge (embSize dive) (markerSmaller large P s)).elim
termination_by mass t
decreasing_by all_goals exact smaller t _

#print axioms reflects
end MultiReflection
