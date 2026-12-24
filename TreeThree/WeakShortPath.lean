import TreeThree.WeakTree
import TreeThree.WeakCount

/-! An elementary height bound for binary continuations. Encode the two
optional child slots separately and reserve zero to indicate absence.
The bound counts labelled slots and need not be sharp. -/
namespace TreeThree.WeakShortPath
open TreeResearch
open NativeBranches (Enters real constructorLaw graft)
open NativeComb (Mono leaf compose ident leafAt)
open CompilerMarkers (pair pairLaw pairKids marker sizePair embSize enterChild)
open MarkerRank (stem unary stemSize intoStem positive)
open BinaryBudget (BinaryCode)
open GreenStem (path branch code double Run)
open WeakTree
variable {X Y Z W A D : Mono} {a b c d e f i j k t : Nat} {xs : List Mono}

def count : Nat → Nat
  | 0 => 1
  | k+1 => (count k)*(count k)+1

theorem pos (k : Nat) : 0 < count k := by cases k <;> simp [count]

def node (k a b : Nat) := 1 + (count k * a + b)

theorem nodeSmall (x : a < count k) (y : b < count k) : node k a b < count (k+1) := by
  have h := Nat.mul_le_mul_left (count k) x
  rw [Nat.mul_succ] at h
  rw [node,count]
  omega

theorem nodeEq (x : b < count k) (y : d < count k) (eq : node k a b = node k c d) :
    a = c ∧ b = d := by
  unfold node at eq
  have e : a = c := by
    rcases Nat.lt_trichotomy a c with h|h|h
    · have m := Nat.mul_le_mul_left (count k) h
      rw [Nat.mul_succ] at m
      omega
    · exact h
    have m := Nat.mul_le_mul_left (count k) h
    rw [Nat.mul_succ] at m
    omega
  subst c
  exact ⟨rfl,by omega⟩

inductive Index : Nat → Nat → Mono → Prop where
  | tip (k) : Index (k+1) (node k 0 0) leaf
  | one {k a X} (h : Index k a X) : Index (k+1) (node k a 0) (unary X)
  | two {k a b X Y} (x : Index k a X) (y : Index k b Y) :
      Index (k+1) (node k a b) (pair X Y)

theorem Index.pos (h : Index k a X) : 0 < a := by cases h <;> simp [node]

theorem Index.bound (h : Index k a X) : a < count k := by
  induction h with
  | tip => exact nodeSmall (WeakShortPath.pos _) (WeakShortPath.pos _)
  | one _ ih => exact nodeSmall ih (WeakShortPath.pos _)
  | two _ _ i j => exact nodeSmall i j

theorem Index.same (h : Index k a X) (g : Index k b Y) (eq : a = b) : X = Y := by
  induction h generalizing b Y with
  | tip k =>
    cases g with
    | tip => rfl
    | one y => exact (Nat.ne_of_lt y.pos (nodeEq (WeakShortPath.pos _) (WeakShortPath.pos _) eq).1).elim
    | two x y => exact (Nat.ne_of_lt y.pos (nodeEq (WeakShortPath.pos _) y.bound eq).2).elim
  | one x ih =>
    cases g with
    | tip => exact (Nat.ne_of_gt x.pos (nodeEq (WeakShortPath.pos _) (WeakShortPath.pos _) eq).1).elim
    | one y => exact congrArg unary (ih y (nodeEq (WeakShortPath.pos _) (WeakShortPath.pos _) eq).1)
    | two y z => exact (Nat.ne_of_lt z.pos (nodeEq (WeakShortPath.pos _) z.bound eq).2).elim
  | two x y ih jh =>
    cases g with
    | tip => exact (Nat.ne_of_gt y.pos (nodeEq y.bound (WeakShortPath.pos _) eq).2).elim
    | one z => exact (Nat.ne_of_gt y.pos (nodeEq y.bound (WeakShortPath.pos _) eq).2).elim
    | two z w =>
      have p := nodeEq y.bound w.bound eq
      exact congrArg₂ pair (ih z p.1) (jh w p.2)

theorem position (g : Normal X) (h : ¬ Enters (path k) X) : ∃ i, Index k i X := by
  induction g generalizing k with
  | tip =>
    cases k with
    | zero => exact (h (ident _)).elim
    | succ k => exact ⟨_,.tip k⟩
  | one x ih =>
    cases k with
    | zero => exact (h (leafAt _)).elim
    | succ k =>
      obtain ⟨i,g⟩ := ih (k:=k) (fun e => h (monoU e))
      exact ⟨_,.one g⟩
  | two x y ih jh =>
    cases k with
    | zero => exact (h (leafAt _)).elim
    | succ k =>
      obtain ⟨i,g⟩ := ih (k:=k) (fun e => h (riseL e _))
      obtain ⟨j,l⟩ := jh (k:=k) (fun e => h (riseR _ e))
      exact ⟨_,.two g l⟩

theorem height (ok : Run t xs) (bin : ∀ X ∈ xs, BinaryCode X)
    (ban : ∀ X ∈ xs, ¬ Enters (path k) X) : xs.length ≤ count k := by
  classical
  have existsIndex (X : Mono) : ∃ i, X ∈ xs → ∃ Y, Index k i Y ∧ Same Y X := by
    by_cases h : X ∈ xs
    · obtain ⟨Y,y,e⟩ := normalize X (bin X h)
      obtain ⟨i,j⟩ := position (k:=k) y (fun g => ban X h (compose g e.1))
      exact ⟨i,fun _ => ⟨Y,j,e⟩⟩
    exact ⟨0,fun m => (h m).elim⟩
  choose id get using existsIndex
  obtain ⟨ys,_,le,all⟩ := WeakCount.charge (k:=count k) ok (fun _ => False) id
    (fun X m _ => by obtain ⟨_,i,_⟩ := get X m; exact i.bound) (by
      intro X m _ Y n _ eq
      obtain ⟨A,i,a⟩ := get X m
      obtain ⟨D,j,d⟩ := get Y n
      obtain rfl := i.same j eq
      exact compose a.2 d.1)
  cases ys with
  | nil => exact le
  | cons => exact (all _ (.head _)).2.elim

theorem five (ok : Run 6 xs) (bin : ∀ X ∈ xs, BinaryCode X)
    (ban : ∀ X ∈ xs, ¬ Enters (path 4) X) : 6 + xs.length < 844424930131964 := by
  have bound := height ok bin ban
  have : count 4 = 677 := by decide
  omega

theorem six (ok : Run 7 xs) (bin : ∀ X ∈ xs, BinaryCode X)
    (ban : ∀ X ∈ xs, ¬ Enters (path 5) X) : 7 + xs.length < 844424930131964 := by
  have bound := height ok bin ban
  have : count 5 = 458330 := by decide
  omega

#print axioms height
#print axioms five
#print axioms six
end TreeThree.WeakShortPath
