import TreeThree.WeakQSBase
import TreeThree.WeakRoot

/-! After the two unary prohibitions every child fork is one of
three small trees. Unary parents over those forks are rank zero
in the corresponding lines of mixed pairs. Only pairs of two
child forks need to be charged separately. -/
namespace TreeThree.WeakChild
open TreeResearch
open NativeBranches (Enters)
open NativeComb (Mono compose ident)
open CompilerMarkers (pair)
open BinaryBudget (BinaryCode)
open GreenStem (path branch pathSize Run)
open WeakTree
open WeakQS (arm armSize armMono root rootMono)
open WeakRoot (Move allowed cost below)
variable {X Y : Mono} {b c i j : Nat} {xs : List Mono}

/-- The cherry, a fork with one extended arm, and a fork with both extended. -/
private def child (i : Nat) : Mono := branch 0 (i/2) ((i+1)/2)

private theorem childOf (ord : b ≤ c) (no : ¬ Enters (branch 0 0 2) (branch 0 b c)) :
    b+c ≤ 2 ∧ child (b+c) = branch 0 b c := by
  have small : ¬2 ≤ c := fun h => no (branchMono le_rfl (Nat.zero_le _) h)
  refine ⟨by omega,?_⟩
  rw [child,show (b+c)/2=b by omega,show (b+c+1)/2=c by omega]

private def tree : Move → Mono
  | .point p => root p.1 p.2
  | .line i r => arm r (child i)

private def Main (X : Mono) (m : Move) := allowed [4,4,4] m ∧ Same (tree m) X

private def Extra (X : Mono) (p : Nat × Nat) :=
  p.1 ≤ p.2 ∧ p.2 ≤ 2 ∧ Same (pair (child p.1) (child p.2)) X

private theorem classify (bin : BinaryCode X) (h : ¬ Enters tall X)
    (no : ¬ Enters (branch 1 0 2) X) : (∃ m, Main X m) ∨ ∃ p, Extra X p := by
  rcases tallCases bin h with ⟨a,e⟩|⟨a,b,c,u,k,e⟩|⟨i,b,c,k,e⟩|⟨b,c,d,f,k,l,e⟩
  · left
    refine ⟨.point (0,a),Nat.zero_le _,?_⟩
    cases a <;> exact e
  · left
    rcases (by omega : a=0 ∨ a=1) with rfl|rfl
    · exact ⟨.point (b+1,c+1),Nat.succ_le_succ k,e⟩
    obtain ⟨sz,eq⟩ := childOf k (fun z => no (compose (monoU z) e.1))
    refine ⟨.line (b+c) 0,show b+c < 3 by omega,?_⟩
    rw [tree,eq]
    exact e
  · left
    obtain ⟨sz,eq⟩ := childOf k (fun z => no (compose (riseR _ z) e.1))
    refine ⟨.line (b+c) (i+1),show b+c < 3 by omega,?_⟩
    rw [tree,eq]
    exact e
  right
  obtain ⟨p,x⟩ := childOf k (fun z => no (compose (riseL z _) e.1))
  obtain ⟨q,y⟩ := childOf l (fun z => no (compose (riseR _ z) e.1))
  rw [←x,←y] at e
  rcases Nat.le_total (b+c) (d+f) with le|le
  · exact ⟨(b+c,d+f),le,q,e⟩
  exact ⟨(d+f,b+c),le,p,(swapped _ _).trans e⟩

private theorem price {m : Move} (h : Main X m) : cost [4,4,4] m ≤ X.nodes.length := by
  rw [←h.2.size]
  have ok := h.1
  cases m with
  | point p =>
    obtain ⟨i,j⟩ := p
    change i ≤ j at ok
    change 1+(i+j) ≤ (root i j).nodes.length
    cases j with
    | zero =>
      have : i=0 := by omega
      subst i
      exact Nat.le_refl _
    | succ j => rw [root,armSize,pathSize]; omega
  | line i r =>
    change i < 3 at ok
    rw [cost,List.getElem?_eq_getElem ok,tree,armSize,child,branchSize]
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    all_goals change 4+r ≤ _; omega

private theorem compare {x y : Move} (h : below x y) : Enters (tree x) (tree y) := by
  cases x <;> cases y
  · exact rootMono h.1 h.2
  · contradiction
  · contradiction
  obtain ⟨rfl,le⟩ := h
  exact armMono le (ident _)

private theorem select {α : Type} (P : Mono → α → Prop) (d : α) :
    ∃ f : Mono → α, ∀ X, (∃ a, P X a) → P X (f X) := by
  classical
  refine ⟨fun X => if h : ∃ a, P X a then Classical.choose h else d,?_⟩
  intro X h
  simp only [dif_pos h]
  exact Classical.choose_spec h

/-- Charge the unordered pairs of child forks. The code 2i+j on
0 ≤ i ≤ j ≤ 2 takes six distinct values, all strictly below seven. -/
private theorem remove (ok : Run 7 xs) (all : ∀ X ∈ xs, (∃ m, Main X m) ∨ ∃ p, Extra X p) :
    ∃ ys, Run 14 ys ∧ xs.length ≤ 7+ys.length ∧ ∀ X ∈ ys, ∃ m, Main X m := by
  obtain ⟨f,take⟩ := select Extra (0,0)
  let P (X : Mono) := ∃ m, Main X m
  let code (X : Mono) := 2*(f X).1+(f X).2
  have ext (X) (m : X ∈ xs) (h : ¬P X) : Extra X (f X) :=
    take X ((all X m).resolve_left h)
  have fits (X) (m : X ∈ xs) (h : ¬P X) : code X < 7 := by
    obtain ⟨a,b,_⟩ := ext X m h
    unfold code
    omega
  obtain ⟨ys,leg,len,mem⟩ := WeakCount.charge ok P code fits (by
    intro X m h Y n k eq
    obtain ⟨a,b,e⟩ := ext X m h
    obtain ⟨c,d,u⟩ := ext Y n k
    unfold code at eq
    have same : f X = f Y := Prod.ext (by omega) (by omega)
    rw [same] at e
    exact compose e.2 u.1)
  exact ⟨ys,leg,len,fun _ m => (mem _ m).2⟩

theorem bound {xs : List Mono} (ok : Run 7 xs)
    (all : ∀ X ∈ xs, BinaryCode X ∧ ¬ Enters tall X ∧ ¬ Enters (branch 1 0 2) X) :
    7+xs.length < 844424930131964 := by
  obtain ⟨ys,run,len,main⟩ := remove ok (fun X m =>
    classify (all X m).1 (all X m).2.1 (all X m).2.2)
  obtain ⟨f,take⟩ := select Main (.point (0,0))
  have rep (X) (m : X ∈ ys) : Main X (f X) := take X (main X m)
  have play : WeakRoot.Play 14 [4,4,4] (ys.map f) := by
    refine ⟨WeakCount.mapOn run f (fun _ m => price (rep _ m)) ?_,?_⟩
    · intro X m Y n e
      exact compose (rep X m).2.2 (compose (compare e) (rep Y n).2.1)
    intro x m
    obtain ⟨X,k,rfl⟩ := List.mem_map.mp m
    exact (rep X k).1
  have cap := WeakRoot.fourteen play
  rw [List.length_map] at cap
  omega

#print axioms bound
end TreeThree.WeakChild
