import TreeThree.WeakCombOne

/-! A first two-fork term at allowance six forces a zero in
a fixed coordinate of every later two-fork term. Before any
lower fork count occurs this is one plane with sum budget two. -/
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

def slot (u v a b : Nat) : Piece :=
  if 1 ≤ u then .t 0 a b else if 1 ≤ v then .t a 0 b else .t a b 0

def coord (u v : Nat) : Piece → Nat × Nat
  | .t a b c => if 1 ≤ u then (b,c) else if 1 ≤ v then (a,c) else (a,b)
  | .o a b => (a,b)
  | _ => (0,0)

theorem slotCoord (u v a b) : coord u v (slot u v a b) = (a,b) := by
  unfold slot
  split_ifs <;> simp_all [coord]

theorem slotCost (u v a b) : fee (slot u v a b) = 5+a+b := by
  unfold slot
  split_ifs <;> simp [fee]

theorem slotOrder (u v : Nat) (x : a ≤ c) (y : b ≤ d) :
    Hit (slot u v a b) (slot u v c d) := by
  unfold slot
  split_ifs <;> apply twoMono <;> omega

theorem slotHit (u v : Nat) (x : a ≤ c) (y : b ≤ d) :
    Hit (.o a b) (slot u v c d) := by
  unfold slot
  split_ifs <;> apply oneTwo <;> omega

def Within (u v : Nat) (x : Piece) :=
  (∃ a, x = .p a) ∨ (∃ a b, x = .o a b) ∨ (∃ a b, x = slot u v a b)

theorem within {x : Piece} (h : u+v+w ≤ 1) (no : ¬ Enters (two u v w) (tree x)) :
    Within u v x := by
  cases x with
  | p a => exact .inl ⟨a,rfl⟩
  | o a b => exact .inr (.inl ⟨a,b,rfl⟩)
  | t a b c =>
    have bad : ¬ (u ≤ a ∧ v ≤ b ∧ w ≤ c) := fun p => no (twoMono p.1 p.2.1 p.2.2)
    right; right
    by_cases x : 1 ≤ u
    · exact ⟨b,c,by rw [slot,if_pos x,show a = 0 by omega]⟩
    by_cases y : 1 ≤ v
    · exact ⟨a,c,by rw [slot,if_neg x,if_pos y,show b = 0 by omega]⟩
    exact ⟨a,b,by rw [slot,if_neg x,if_neg y,show c = 0 by omega]⟩
  | r => exact (no (twoThree (by omega))).elim

def Low (x : Piece) := (∃ a, x = .p a) ∨ (∃ a b, x = .o a b)

theorem lowerFee (ok : Play (t+5) ys) : Legal Hit (fun x => fee x - 5) t ys := by
  induction ys generalizing t with
  | nil => trivial
  | cons x ys ih =>
    exact ⟨by dsimp only; have := ok.1; omega,ok.2.1,ih ok.2.2⟩

theorem before (ok : Play 7 ys) (all : ∀ x ∈ ys, Within u v x)
    (out : ∀ x ∈ ys, ¬ Low x) : 7+ys.length ≤ 20 := by
  have only (x) (m : x ∈ ys) : ∃ a b, x = slot u v a b := by
    rcases all x m with h|h|h
    · exact (out x m (.inl h)).elim
    · exact (out x m (.inr h)).elim
    exact h
  have cap := WeakCount.plane (l:=0) (k:=0) (lowerFee (t:=2) ok)
    (fun _ => True) (fun x => (coord u v x).1) (fun x => (coord u v x).2)
    (fun _ => 0) (fun _ => 0) (by
      intro x m _
      obtain ⟨a,b,rfl⟩ := only x m
      simp only [slotCoord,slotCost]
      omega)
    (fun _ _ h => (h trivial).elim) (by
      intro x m _ y n _ i j
      obtain ⟨a,b,rfl⟩ := only x m
      obtain ⟨c,d,rfl⟩ := only y n
      simp only [slotCoord] at i j
      exact slotOrder u v i j)
    (fun _ _ h => (h trivial).elim)
  change 2+ys.length+1 ≤ 16 at cap
  omega

#print axioms before
end TreeThree.WeakComb
