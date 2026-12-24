import TreeThree.WeakTreeBase

/-! A two-fork obstruction leaves only paths and one-fork trees.
Two unary vertices over a cherry leave roots with at most one fork
in each child and every such fork is at the child root. -/
namespace TreeThree.WeakTree
open TreeResearch
open NativeBranches (Enters real constructorLaw graft)
open NativeComb (Mono leaf compose ident leafAt)
open CompilerMarkers (pair pairLaw pairKids marker sizePair embSize enterChild)
open MarkerRank (stem unary stemSize intoStem positive)
open BinaryBudget (BinaryCode)
open GreenStem (path branch code double Run)
open Sorted (Triple ordered below cost)
open WeakPaths (Path One Three WithLine)
variable {X Y Z W A D : Mono} {a b c d e f i j k t : Nat} {xs : List Mono}

def cherry := pair leaf leaf
def tall := unary (unary cherry)
def left := pair (path 1) cherry
def right := pair leaf (branch 0 0 1)

theorem noCherry (x : Normal X) (no : ¬ Enters cherry X) : ∃ a, X = path a := by
  induction x with
  | tip => exact ⟨0,rfl⟩
  | one _ ih =>
    obtain ⟨a,rfl⟩ := ih (fun e => no (up e))
    exact ⟨a+1,rfl⟩
  | two => exact (no (monoPair (leafAt _) (leafAt _))).elim

theorem sorted (i j : Nat) : ∃ b c, b ≤ c ∧ Same (branch 0 b c) (pair (path i) (path j)) := by
  rcases Nat.le_total i j with h|h
  · exact ⟨i,j,h,Same.refl _⟩
  exact ⟨j,i,h,swapped _ _⟩

theorem single (x : Normal X) (no : ¬ Enters double X) :
    (∃ a, X = path a) ∨ ∃ a b c, b ≤ c ∧ Same (branch a b c) X := by
  induction x with
  | tip => exact .inl ⟨0,rfl⟩
  | one _ ih =>
    rcases ih (fun e => no (up e)) with ⟨a,rfl⟩|⟨a,b,c,k,e⟩
    · exact .inl ⟨a+1,rfl⟩
    exact .inr ⟨a+1,b,c,k,e.up⟩
  | two x y _ _ =>
    obtain ⟨i,rfl⟩ := noCherry x (fun e => no (monoPair e (leafAt _)))
    obtain ⟨j,rfl⟩ := noCherry y (fun e => no (compose (swap _ _) (monoPair (leafAt _) e)))
    exact .inr ⟨0,sorted i j⟩

theorem doubleCase (h : BinaryCode X) (no : ¬ Enters double X) : Path X ∨ One X := by
  obtain ⟨A,x,e⟩ := normalize X h
  rcases single x (fun d => no (compose d e.1)) with ⟨i,rfl⟩|⟨a,b,c,k,d⟩
  · exact .inl ⟨i,e⟩
  exact .inr ⟨a,b,c,k,d.trans e⟩

def Low (X : Mono) :=
  (∃ i, X = path i) ∨ ∃ b c, b ≤ c ∧ Same (branch 0 b c) X

theorem low (x : Normal X) (no : ¬ Enters (unary cherry) X) : Low X := by
  cases x with
  | tip => exact .inl ⟨0,rfl⟩
  | one x =>
    obtain ⟨i,rfl⟩ := noCherry x (fun e => no (monoU e))
    exact .inl ⟨i+1,rfl⟩
  | two x y =>
    obtain ⟨i,rfl⟩ := noCherry x (fun e => no (riseL e _))
    obtain ⟨j,rfl⟩ := noCherry y (fun e => no (riseR _ e))
    exact .inr (sorted i j)

def Short (X : Mono) := ∃ a b c, a ≤ 1 ∧ b ≤ c ∧ Same (branch a b c) X
def Mixed (X : Mono) :=
  ∃ i b c, b ≤ c ∧ Same (pair (path i) (branch 0 b c)) X
def Both (X : Mono) := ∃ b c d e, b ≤ c ∧ d ≤ e ∧
  Same (pair (branch 0 b c) (branch 0 d e)) X

theorem tallCases (h : BinaryCode X) (no : ¬ Enters tall X) :
    Path X ∨ Short X ∨ Mixed X ∨ Both X := by
  obtain ⟨A,x,k⟩ := normalize X h
  have ban : ¬ Enters tall A := fun e => no (compose e k.1)
  cases x with
  | tip => exact .inl ⟨0,k⟩
  | one x =>
    rcases low x (fun e => ban (monoU e)) with ⟨i,rfl⟩|⟨b,c,h,e⟩
    · exact .inl ⟨i+1,k⟩
    exact .inr (.inl ⟨1,b,c,le_rfl,h,e.up.trans k⟩)
  | two x y =>
    right
    rcases low x (fun e => ban (riseL e _)) with ⟨i,rfl⟩|⟨b,c,m,e⟩
    · rcases low y (fun e => ban (riseR _ e)) with ⟨j,rfl⟩|⟨b,c,m,e⟩
      · obtain ⟨b,c,m,e⟩ := sorted i j
        exact .inl ⟨0,b,c,by decide,m,e.trans k⟩
      exact .inr (.inl ⟨i,b,c,m,((Same.refl _).paired e).trans k⟩)
    rcases low y (fun e => ban (riseR _ e)) with ⟨j,rfl⟩|⟨d,f,n,g⟩
    · exact .inr (.inl ⟨j,b,c,m,((Same.refl _).paired e).trans ((swapped _ _).trans k)⟩)
    exact .inr (.inr ⟨b,c,d,f,m,n,(e.paired g).trans k⟩)

theorem cherryIn (b c : Nat) : Enters cherry (branch 0 b c) :=
  monoPair (leafAt _) (leafAt _)

theorem edgeIn (b c : Nat) : Enters (path 1) (branch 0 b c) := riseL (leafAt _) _

theorem stepIn (b : Nat) (big : 1 ≤ c) : Enters (branch 0 0 1) (branch 0 b c) :=
  monoPair (leafAt _) (monoPath big)

theorem leftCase (h : BinaryCode X) (ban : ¬ Enters tall X) (no : ¬ Enters left X) :
    Path X ∨ Three X := by
  rcases tallCases h ban with p|p|⟨i,b,c,k,e⟩|⟨b,c,d,f,_,_,e⟩
  · exact .inl p
  · exact .inr (.inl p)
  · cases i with
    | zero => exact .inr (.inr ⟨b,c,k,e⟩)
    | succ i => exact (no (compose (monoPair (monoPath (by omega)) (cherryIn _ _)) e.1)).elim
  exact (no (compose (monoPair (edgeIn _ _) (cherryIn _ _)) e.1)).elim

theorem rightCase (h : BinaryCode X) (ban : ¬ Enters tall X) (no : ¬ Enters right X) :
    Path X ∨ WithLine X := by
  rcases tallCases h ban with p|p|⟨i,b,c,k,e⟩|⟨b,c,d,f,k,l,e⟩
  · exact .inl p
  · exact .inr (.inl p)
  · have small : ¬ 1 ≤ c := fun m => no (compose (monoPair (leafAt _) (stepIn b m)) e.1)
    have : b = 0 := by omega
    have : c = 0 := by omega
    subst b c
    exact .inr (.inr (.inl ⟨i,e⟩))
  have u : ¬ 1 ≤ c := fun m =>
    no (compose (swap _ _) (compose (monoPair (stepIn b m) (leafAt _)) e.1))
  have v : ¬ 1 ≤ f := fun m => no (compose (monoPair (leafAt _) (stepIn d m)) e.1)
  have : b = 0 := by omega
  have : c = 0 := by omega
  have : d = 0 := by omega
  have : f = 0 := by omega
  subst b c d f
  exact .inr (.inr (.inr e))

#print axioms doubleCase
#print axioms leftCase
#print axioms rightCase
end TreeThree.WeakTree
