import TreeThree.Alphabet
import CombLevels
import OuterReserveIdeal

/-!
The terminal class is recognizable by three small forbidden patterns.
A three-leaf star or two nontrivial branches at a fork rule out a comb.
Within combs, the minimal three-fork comb detects all words with three
or more forks. No search through arbitrary representing words is needed.
-/

namespace Patterns
open TreeResearch
open NativeBranches (address addressMem addressInj addressMeet meet meetAt real)

/-- Resolve a prefix meet by its index, replacing the existential choice
in the native realization. Membership guarantees that the lookup succeeds. -/
private def meetIndex {q : Nat} (T : NativeBranches.Tree q)
    (x y : Fin T.nodes.length) : Fin T.nodes.length :=
  (T.nodes.finIdxOf? (meet (address T x) (address T y))).get
    (Option.isSome_iff_ne_none.mpr (fun h =>
      List.finIdxOf?_eq_none_iff.mp h (meetAt (T:=T) (p:=[]) _ (addressMem T x))))

private theorem meet_eq {q : Nat} (T : NativeBranches.Tree q) :
    meetIndex T = (real T).meet := by
  funext x y
  apply addressInj T
  rw [addressMeet]
  exact (List.finIdxOf?_eq_some_iff.mp (Option.some_get _).symm).1

def realize {q : Nat} (T : NativeBranches.Tree q) : Tree q where
  n := T.nodes.length
  nonempty := List.length_pos_of_mem T.root
  colour i := T.colour (address T i)
  meet := meetIndex T
  idem := by rw [meet_eq]; exact (real T).idem
  comm := by rw [meet_eq]; exact (real T).comm
  assoc := by rw [meet_eq]; exact (real T).assoc
  ancestorsLinear := by rw [meet_eq]; exact (real T).ancestorsLinear

theorem realize_eq {q : Nat} (T : NativeBranches.Tree q) : realize T = real T := by
  unfold realize
  simp only [meet_eq]
  rfl

open CombLevels TerminalAssembly BinaryNative OuterReserveObstruction

/-- Detect the two obstructions to being a comb. -/
def outside (T : Tree 1) : Bool :=
  Alphabet.fits (realize (CompilerMarkers.marker 3 1)) T ||
  Alphabet.fits (realize doubleEdge) T

theorem outside_iff {T : Tree 1} : outside T = true ↔ ¬ Full T := by
  rw [outside, Bool.or_eq_true, Alphabet.fits_iff, Alphabet.fits_iff,
    realize_eq, realize_eq, OuterReserveIdeal.fullIff, Clean, whole, whole]
  change _ ↔ ¬(¬Nonempty (Embedding star T) ∧ ¬Nonempty (Embedding forkEdges T))
  rw [← not_or, Classical.not_not]
  rfl

private def three : Word := ⟨0, [0, 0, 0]⟩

private theorem detects {s : Word} (h : 3 ≤ forks s) :
    FinalLines.E (tree three) (tree s) := by
  apply subRuns
  rcases s with ⟨a, rs⟩
  change 3 ≤ rs.length at h
  match rs with
  | [] | [_] | [_,_] => simp at h
  | b::c::d::tail =>
    exact .take (Nat.zero_le a) (.take (Nat.zero_le b) (.take (Nat.zero_le c)
      (.take (Nat.zero_le d) (NativeWQO.nilSub tail))))

/-- Detect the complement of the final class of combs with at most two forks. -/
def test (T : Tree 1) : Bool :=
  outside T || Alphabet.fits (realize (NativeComb.tree (letters three))) T

theorem test_iff {T : Tree 1} : test T = true ↔ ¬ AtMostTwo T := by
  rw [test, Bool.or_eq_true, outside_iff, Alphabet.fits_iff, realize_eq]
  change (¬ Full T ∨ FinalLines.E (tree three) T) ↔ ¬ AtMostTwo T
  constructor
  · rintro (h | h) small
    · obtain ⟨s, rep, _⟩ := smallFull small
      exact h ⟨s, rep⟩
    · exact disjoint ⟨three, canonical _, by decide⟩ small h
  · intro h
    by_cases full : Full T
    · obtain ⟨s, rep⟩ := full
      have many : 3 ≤ forks s := Nat.le_of_not_gt (fun lt =>
        h (smallMember rep (Nat.le_of_lt_succ lt)))
      exact Or.inr (FinalLines.comp (detects many) rep.2.2)
    · exact Or.inl full

end Patterns
