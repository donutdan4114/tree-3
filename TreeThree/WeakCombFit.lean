import TreeThree.WeakCombBase

/-! A skipped fork contributes one unary step on the main path.
Record all ways of selecting one or two of the first three forks. -/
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

variable {u v w : Nat}

theorem merge (i j : Nat) (X : Mono) : stem (i+j) X = stem i (stem j X) := by
  induction i with
  | zero => simp [MarkerRank.stem]
  | succ i ih => rw [Nat.succ_add,MarkerRank.stem,MarkerRank.stem,ih]

theorem skip (h : u ≤ a+1+b) (e : Enters X Y) :
    Enters (stem u X) (fork a (stem b Y)) := by
  refine compose (monoStem h e) ?_
  rw [Nat.add_assoc,merge]
  exact monoStem le_rfl (by rw [merge]; exact riseL (ident _) _)

theorem pathOne (h : u ≤ a+1+b) : Enters (path u) (one a b) :=
  skip h (ident _)

theorem pathTwo (h : u ≤ a+1+b+1+c) : Enters (path u) (two a b c) :=
  compose (pathOne (a:=a) (b:=b+1+c) (by omega)) (forkMono le_rfl (pathOne le_rfl))

theorem pathThree (h : u ≤ a+1+b+1+c+1+d) : Enters (path u) (three a b c d) :=
  compose (pathOne (a:=a) (b:=b+1+c+1+d) (by omega)) (forkMono le_rfl (pathTwo le_rfl))

theorem oneTwo (h : (u ≤ a ∧ v ≤ b+1+c) ∨ (u ≤ a+1+b ∧ v ≤ c)) :
    Enters (one u v) (two a b c) := by
  rcases h with ⟨x,y⟩|⟨x,y⟩
  · exact forkMono x (pathOne y)
  exact skip x (monoPair (monoPath y) (ident _))

theorem twoThree (h : (u ≤ a ∧ v ≤ b ∧ w ≤ c+1+d) ∨
    (u ≤ a ∧ v ≤ b+1+c ∧ w ≤ d) ∨ (u ≤ a+1+b ∧ v ≤ c ∧ w ≤ d)) :
    Enters (two u v w) (three a b c d) := by
  rcases h with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
  · exact forkMono x (oneTwo (.inl ⟨y,z⟩))
  · exact forkMono x (oneTwo (.inr ⟨y,z⟩))
  exact skip x (monoPair (oneMono y z) (ident _))

theorem oneThree (h : (u ≤ a ∧ v ≤ b+1+c+1+d) ∨
    (u ≤ a+1+b ∧ v ≤ c+1+d) ∨ (u ≤ a+1+b+1+c ∧ v ≤ d)) :
    Enters (one u v) (three a b c d) := by
  rcases h with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact forkMono x (pathTwo y)
  · exact skip x (monoPair (pathOne y) (ident _))
  exact compose (oneTwo (a:=a) (b:=b+1+c) (c:=d) (.inr ⟨by omega,y⟩))
    (forkMono le_rfl (skip le_rfl (ident _)))

theorem oneFour (h : u+v ≤ 3) : Enters (one u v) four := by
  cases u with
  | zero => exact forkMono le_rfl (pathThree (by omega))
  | succ u =>
    have e : Enters (one u v) (three 0 0 0 0) := oneThree (by omega)
    exact riseL e _

theorem twoFour (h : u+v+w ≤ 1) : Enters (two u v w) four :=
  inLeft (twoThree (by omega)) _

theorem oneSmall (h : u+v ≤ 3) (ok : Run t xs) (all : ∀ X ∈ xs, Form X)
    (ban : ∀ X ∈ xs, ¬ Enters (one u v) X) :
    ∃ ys, Play t ys ∧ ys.length = xs.length ∧ ∀ y ∈ ys, ¬ Enters (one u v) (tree y) := by
  obtain ⟨ys,leg,len,each⟩ := project ok (fun X m =>
    (all X m).resolve_right (fun e => ban X m (compose (oneFour h) e)))
  refine ⟨ys,leg,len,?_⟩
  intro y m e
  obtain ⟨X,k,g⟩ := each y m
  exact ban X k (compose e g.1)

theorem twoSmall (h : u+v+w ≤ 1) (ok : Run t xs) (all : ∀ X ∈ xs, Form X)
    (ban : ∀ X ∈ xs, ¬ Enters (two u v w) X) :
    ∃ ys, Play t ys ∧ ys.length = xs.length ∧ ∀ y ∈ ys, ¬ Enters (two u v w) (tree y) := by
  obtain ⟨ys,leg,len,each⟩ := project ok (fun X m =>
    (all X m).resolve_right (fun e => ban X m (compose (twoFour h) e)))
  refine ⟨ys,leg,len,?_⟩
  intro y m e
  obtain ⟨X,k,g⟩ := each y m
  exact ban X k (compose e g.1)

#print axioms oneThree
#print axioms twoThree
end TreeThree.WeakComb
