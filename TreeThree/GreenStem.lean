import TreeThree.GreenStemLevels
import TreeThree.GoucherRuns
import BinaryBudget

/-! Verify the numerical lower bound in Giroux, arXiv:2601.19658.
Start with the ternary star and the two-fork comb. Then play one-fork
trees with decreasing stem length and sorted arms, followed by paths.
The allowance for the first move is four vertices. -/
namespace TreeThree.GreenStem
open TreeResearch GlobalExchange
open NativeBranches (Enters real constructorLaw forcedDive)
open NativeComb (Mono leaf compose)
open CompilerMarkers (pair pairLaw marker sizePair embSize)
open MarkerRank (stem unary stemSize intoStem)
open BinaryBudget (BinaryCode binaryStem binaryLeaf binaryPair)
open GoucherRuns (weak)
open Sorted (Triple Play below cost ordered)

def path (a : Nat) := stem a leaf

def branch (a b c : Nat) := stem a (pair (path b) (path c))

def code (x : Triple) := branch x.1 x.2.1 x.2.2

def double := pair (pair leaf leaf) leaf

abbrev Run := Legal (α:=Mono) Enters (fun X => X.nodes.length)

variable {a b c d e f k t : Nat} {X Y Z : Mono}

theorem pathSize (a : Nat) : (path a).nodes.length = a+1 := stemSize _ _

theorem codeSize (x : Triple) : (code x).nodes.length = 3 + cost x := by
  rw [code,branch,stemSize,sizePair,pathSize,pathSize]
  unfold cost
  omega

theorem through (h : Enters (pair X Y) (stem k Z)) : Enters (pair X Y) Z := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨_,d⟩ := forcedDive _ _ _ _ (by decide : 1<2) h
    exact ih d

theorem noPath (k : Nat) : ¬ Enters (pair X Y) (path k) := by
  intro h
  have le : (pair X Y).nodes.length ≤ 1 := embSize (through h)
  rw [sizePair] at le
  have := List.length_pos_of_mem X.root
  omega

theorem noBranch (k : Nat) : ¬ Enters (branch a b c) (path k) :=
  fun h => noPath k (compose (intoStem _ _) h)

theorem noDouble (x : Triple) : ¬ Enters double (code x) := by
  intro h
  rcases (pairLaw ..).mp (through h) with ⟨e,_⟩|⟨e,_⟩|e|e
  all_goals exact noPath _ e

theorem pathOrder (h : Enters (path a) (path b)) : a ≤ b := by
  have le := embSize h
  rw [pathSize,pathSize] at le
  omega

theorem layerOrder (bc : b ≤ c) (ef : e ≤ f)
    (h : Enters (branch a b c) (branch d e f)) : a ≤ d ∧ b ≤ e ∧ c ≤ f := by
  induction d generalizing a with
  | zero =>
    cases a with
    | zero =>
      rcases (pairLaw ..).mp h with ⟨r,s⟩|⟨r,s⟩|k|k
      · exact ⟨Nat.le_refl _,pathOrder r,pathOrder s⟩
      · have := pathOrder s
        omega
      · exact (noPath _ k).elim
      exact (noPath _ k).elim
    | succ a =>
      have bad : ∃ i, Enters (branch a b c) (CompilerMarkers.pairKids (path e) (path f) i) := by
        rcases (constructorLaw ..).mp h with ⟨_,g,_,hit⟩|⟨i,j⟩
        · exact ⟨g 0,hit 0⟩
        exact ⟨i,compose (intoStem 1 _) j⟩
      obtain ⟨i,g⟩ := bad
      unfold CompilerMarkers.pairKids at g
      split at g <;> exact (noBranch _ g).elim
  | succ d ih =>
    cases a with
    | zero =>
      obtain ⟨_,g⟩ := forcedDive _ _ _ _ (by decide : 1<2) h
      exact ⟨Nat.zero_le _,(ih (a:=0) g).2⟩
    | succ a =>
      have sub : Enters (branch a b c) (branch d e f) := by
        rcases (constructorLaw ..).mp h with ⟨_,_,_,hit⟩|⟨_,j⟩
        · exact hit 0
        exact compose (intoStem 1 _) j
      exact ⟨Nat.succ_le_succ (ih sub).1,(ih sub).2⟩

theorem replay {xs : List Triple} (ok : Play t xs) : Run (3+t) (xs.map code) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,?_,ih ⟨ok.1.2.2,fun _ h => ok.2 _ (.tail _ h)⟩⟩
    · dsimp only; rw [codeSize]
      exact Nat.add_le_add_left ok.1.1 3
    intro U m e
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
    exact ok.1.2.1 _ h (layerOrder (ok.2 _ (.head _)) (ok.2 _ (.tail _ h)) e)

theorem paths (k : Nat) : ∃ xs, Run k xs ∧ xs.length = k ∧ ∀ X ∈ xs, ∃ a < k, X = path a := by
  induction k with
  | zero => exact ⟨[],trivial,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨xs,h,len,all⟩ := ih
    refine ⟨path k::xs,⟨Nat.le_of_eq (pathSize k),?_,relax h (by omega)⟩,by simp [len],?_⟩
    · intro X m e
      obtain ⟨a,lt,rfl⟩ := all X m
      exact Nat.not_le_of_gt lt (pathOrder e)
    intro X m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨k,Nat.lt_succ_self _,rfl⟩
    obtain ⟨a,lt,rfl⟩ := all X m
    exact ⟨a,Nat.lt_succ_of_lt lt,rfl⟩

theorem giroux : 844424930131960 ≤ weak 3 := by
  obtain ⟨xs,ok,len⟩ := triples
  have head : Run 4 (marker 3 1::double::xs.map code) := by
    refine ⟨Nat.le_refl _,?_,Nat.le_refl _,?_,replay ok⟩
    · intro X m
      rcases List.mem_cons.mp m with rfl|m
      · exact binaryPair (binaryPair binaryLeaf binaryLeaf) binaryLeaf
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact binaryStem _ (binaryPair (binaryStem _ binaryLeaf) (binaryStem _ binaryLeaf))
    intro X m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact noDouble x
  obtain ⟨ys,tail,sz,all⟩ := paths (4+(marker 3 1::double::xs.map code).length)
  have run := DecimalExchange.join head tail (by
    intro X h Y m
    obtain ⟨k,_,rfl⟩ := all Y m
    rcases List.mem_cons.mp h with rfl|h
    · exact binaryStem _ binaryLeaf
    rcases List.mem_cons.mp h with rfl|h
    · exact noPath _
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact noBranch _)
  have full : TreeLegal 4 (((marker 3 1::double::xs.map code) ++ ys).map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) run
  have cap := (peakSpec 4 (fun _ : Tree 1 => True)).2 _ full (fun _ _ => trivial)
  rw [List.length_map,List.length_append,sz,List.length_cons,List.length_cons,List.length_map,len] at cap
  exact cap

#print axioms layerOrder
#print axioms giroux
end TreeThree.GreenStem
