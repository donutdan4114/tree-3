import TreeThree.WeakCombFit

/-! If the first comb has one fork, the survivors lie in a small
number of lines. The proof grants twelve lines to the two-fork
sector, a deliberately loose bound that makes the labels uniform. -/
namespace TreeThree.WeakComb
open TreeResearch
open NativeBranches (Enters real constructorLaw graft)
open NativeComb (Mono leaf compose ident leafAt)
open CompilerMarkers (pair pairLaw pairKids marker sizePair embSize enterChild)
open MarkerRank (stem unary stemSize intoStem positive)
open BinaryBudget (BinaryCode)
open GreenStem (path branch code double Run)
open WeakTree
variable {X Y Z W A D : Mono} {a b c d e f i j k t : Nat} {xs : List Mono}

variable {u v w : Nat} {ys : List Piece}

def index (u a b : Nat) := if a < u then a else u+b

theorem indexSmall (no : ¬ (u ≤ a ∧ v ≤ b)) : index u a b < u+v := by
  unfold index
  split <;> omega

theorem indexOrder (eq : index u a b = index u c d) (le : a+b ≤ c+d) :
    a ≤ c ∧ b ≤ d := by
  unfold index at eq
  split at eq <;> split at eq <;> omega

def line (a b c : Nat) :=
  if 2 ≤ a then 2*b+c else if 2 ≤ b then 4+2*a+c else 8+2*a+b

def Limited (a b c : Nat) := (a < 2 ∨ b < 2) ∧ (a < 2 ∨ c < 2) ∧ (b < 2 ∨ c < 2)

theorem limited (h : u+v ≤ 3) (no : ¬ Enters (one u v) (two a b c)) : Limited a b c := by
  have rule : ¬ ((u ≤ a ∧ v ≤ b+1+c) ∨ (u ≤ a+1+b ∧ v ≤ c)) := fun p => no (oneTwo p)
  unfold Limited
  omega

theorem lineSmall (s : Limited a b c) : line a b c < 12 := by
  unfold Limited at s
  unfold line
  split <;> try split
  all_goals omega

theorem lineOrder (s : Limited a b c) (t : Limited d e f)
    (eq : line a b c = line d e f) (le : a+b+c ≤ d+e+f) :
    a ≤ d ∧ b ≤ e ∧ c ≤ f := by
  unfold Limited at s t
  unfold line at eq
  split_ifs at eq <;> omega

def Lone (u a b c d : Nat) :=
  (u = 0 ∧ b+c+d = 0) ∨ (u = 1 ∧ a+c+d = 0) ∨
  (u = 2 ∧ a+b+d = 0) ∨ (u = 3 ∧ a+b+c = 0)

theorem lone (h : u+v ≤ 3) (no : ¬ Enters (one u v) (three a b c d)) :
    Lone u a b c d := by
  have rule : ¬ ((u ≤ a ∧ v ≤ b+1+c+1+d) ∨
      (u ≤ a+1+b ∧ v ≤ c+1+d) ∨ (u ≤ a+1+b+1+c ∧ v ≤ d)) :=
    fun p => no (oneThree p)
  unfold Lone
  omega

def group (u : Nat) : Piece → Nat
  | .p _ => 0
  | .o a b => 1 + index u a b
  | .t a b c => 4 + line a b c
  | .r _ _ _ _ => 16

theorem tag {x : Piece} (h : u+v ≤ 3) (no : ¬ Enters (one u v) (tree x)) :
    match x with
    | .p _ => group u x = 0
    | .o _ _ => 1 ≤ group u x ∧ group u x < 4
    | .t _ _ _ => 4 ≤ group u x ∧ group u x < 16
    | .r _ _ _ _ => group u x = 16 := by
  cases x with
  | p => rfl
  | r => rfl
  | o a b =>
    have r := indexSmall (a:=a) (b:=b) (u:=u) (v:=v) (fun p => no (oneMono p.1 p.2))
    simp only [group]
    omega
  | t a b c =>
    have r := lineSmall (limited (a:=a) (b:=b) (c:=c) h no)
    simp only [group]
    omega

theorem groupOrder {x y : Piece} (h : u+v ≤ 3)
    (no : ¬ Enters (one u v) (tree x)) (ban : ¬ Enters (one u v) (tree y))
    (eq : group u x = group u y) (le : fee x ≤ fee y) : Hit x y := by
  have m := tag h no
  have n := tag h ban
  cases x <;> cases y <;> dsimp only at m n <;> try omega
  · simp only [fee] at le
    exact monoPath (by omega)
  · simp only [fee] at le
    simp only [group] at eq
    have r := indexOrder (Nat.add_left_cancel eq) (by omega)
    exact oneMono r.1 r.2
  · simp only [fee] at le
    simp only [group] at eq
    have r := lineOrder (limited h no) (limited h ban) (Nat.add_left_cancel eq) (by omega)
    exact twoMono r.1 r.2.1 r.2.2
  · simp only [fee] at le
    have r := lone h no
    have s := lone h ban
    unfold Lone at r s
    apply threeMono <;> omega

theorem afterOne (h : u+v ≤ 3) (ok : Play 7 ys)
    (ban : ∀ x ∈ ys, ¬ Enters (one u v) (tree x)) :
    7+ys.length < 844424930131964 := by
  have cap := WeakCount.lines (l:=17) ok (group u) fee (by
    intro x m
    have g := tag h (ban x m)
    refine ⟨?_,le_rfl⟩
    cases x <;> dsimp only at g <;> omega)
    (fun x m y n => groupOrder h (ban x m) (ban y n))
  omega

#print axioms afterOne
end TreeThree.WeakComb
