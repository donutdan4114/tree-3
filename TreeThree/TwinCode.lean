import TreeThree.TwinCodeOrder

/-! Five decreasing stems over a fork fund the marker replay. The
fork cannot sit below the root of any code, even when P is a leaf. -/
namespace TreeThree.Twin
open TreeResearch NativeBranches FundingShapes EJ
open T5 (arms pair)
open Shift (Payload Clean)
open MixedOrder (main frameEnter Fits)

variable {w P A X Y : Bi} {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}

private theorem member (m : X ∈ pad P) :
    ∃ d, X = stem C (d+1) (pair P (leaf B)) := by
  simp only [pad,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact ⟨4,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨0,rfl⟩

private theorem cleanStem (c : Clean A) (d : Nat) : Clean (stem C d A) := by
  induction d with
  | zero => exact c
  | succ _ ih => exact ShiftGood.unitClean ih

private theorem insert (d : Nat) (A : Bi) : Enters A (stem C d A) := by
  induction d with
  | zero => exact EChain.self _
  | succ _ ih => exact into ih (SevenArms.up _)

theorem padClean (_b : Has P) (c : Clean P) (m : X ∈ pad P) : Clean X := by
  obtain ⟨d,rfl⟩ := member m
  exact cleanStem (Nine.cleanPair c Eight.cleanB) _

theorem padBlue (b : Has P) (_c : Clean P) (m : X ∈ pad P) : Has X := by
  obtain ⟨d,rfl⟩ := member m
  exact into b (into (T5Wide.pairMark P (leaf B)) (insert _ _))

private theorem noFork (P : Bi) (i : Form w P) :
    ¬ Enters (unary C (pair P (leaf B))) i.out := by
  intro e
  cases i with
  | low A _ _ no =>
    obtain ⟨j,d⟩ := below e
    rcases EJPrelude.twoCases j with rfl|rfl
    · exact larger P (fun _ : Fin 1 => leaf B) d
    exact no (into (main _) d)
  | root => exact noPairTag P (leaf B) (into (SevenArms.up _) e)
  | frame xs _ no =>
    obtain ⟨j,d⟩ := below e
    cases j using Fin.cases with
    | zero => exact noPairTag P (leaf B) d
    | succ j => exact no j (into (main _) d)

theorem padSep (_b : Has P) (_c : Clean P) (i : Form w P) (m : X ∈ pad P) :
    ¬ Enters X i.out := by
  obtain ⟨d,rfl⟩ := member m
  have sub : Enters (unary C (pair P (leaf B))) (stem C (d+1) (pair P (leaf B))) :=
    SevenArms.rise (xs:=fun _ : Fin 1 => stem C d (pair P (leaf B))) (i:=0) (insert _ _)
  exact fun e => noFork P i (into sub e)

private theorem descent {l : List Bi} {s : Nat}
    (fit : ∀ X ∈ l, X.nodes.length ≤ s)
    (strict : l.Pairwise (fun X Y => Y.nodes.length < X.nodes.length)) :
    TreeLegal s (l.map real) := by
  induction l generalizing s with
  | nil => trivial
  | cons X l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp strict
    refine ⟨fit _ (.head _),?_,ih (fun Y h => (fit _ (.tail _ h)).trans (Nat.le_succ s)) rest⟩
    intro T m e
    obtain ⟨Y,h,rfl⟩ := List.mem_map.mp m
    exact Nat.not_le_of_lt (first Y h) (EChain.mono ((NativeBranches.exact ..).mpr e))

private theorem size (P : Bi) (d : Nat) :
    (stem C d (pair P (leaf B))).nodes.length = P.nodes.length + 2 + d := by
  induction d with
  | zero =>
    rw [FundingShapes.stem,EightFour.pairSize,show (leaf B).nodes.length = 1 from rfl]
    omega
  | succ d ih => rw [FundingShapes.stem,T5.unarySize,ih]; omega

theorem padLegal {t : Nat} (sz : P.nodes.length ≤ t) : TreeLegal (t+7) ((pad P).map real) := by
  apply descent
  · intro X m
    simp only [pad,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl <;> rw [size] <;> omega
  simp only [pad,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,size]
  repeat' apply And.intro
  all_goals first | exact .nil | simp [size]

#print axioms padLen
#print axioms padClean
#print axioms padBlue
#print axioms padSep
#print axioms padLegal
end TreeThree.Twin
