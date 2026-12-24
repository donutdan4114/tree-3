import TreeThree.WeakPathsBase
import TreeThree.ExtraCapGainRoot

/-! Rebuild any native binary tree using just leaf, unary and pair.
Native embeddings need not preserve the root. All replacements here
preserve both directions of embedding, hence also the vertex count. -/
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

def Same (X Y : Mono) := Enters X Y ∧ Enters Y X

theorem Same.refl (X) : Same X X := ⟨ident _,ident _⟩
theorem Same.symm (h : Same X Y) : Same Y X := ⟨h.2,h.1⟩
theorem Same.trans (g : Same X Y) (h : Same Y Z) : Same X Z :=
  ⟨compose g.1 h.1,compose h.2 g.2⟩
theorem Same.size (h : Same X Y) : X.nodes.length = Y.nodes.length :=
  Nat.le_antisymm (embSize h.1) (embSize h.2)

theorem inLeft (e : Enters X Y) (Z) : Enters X (pair Y Z) :=
  enterChild X (pairKids Y Z) 0 e

theorem inRight (Y) (e : Enters X Z) : Enters X (pair Y Z) :=
  enterChild X (pairKids Y Z) 1 e

theorem monoPair (e : Enters X Y) (f : Enters Z W) : Enters (pair X Z) (pair Y W) :=
  (pairLaw ..).mpr (.inl ⟨e,f⟩)

theorem swap (X Y) : Enters (pair X Y) (pair Y X) :=
  (pairLaw ..).mpr (.inr (.inl ⟨ident _,ident _⟩))

theorem swapped (X Y) : Same (pair X Y) (pair Y X) := ⟨swap _ _,swap _ _⟩

theorem Same.paired (g : Same X Y) (h : Same Z W) : Same (pair X Z) (pair Y W) :=
  ⟨monoPair g.1 h.1,monoPair g.2 h.2⟩

theorem rise {n : Nat} {us : Fin n → Mono} {i : Fin n} (e : Enters X (us i)) :
    Enters (unary X) (graft 0 us) :=
  (constructorLaw ..).mpr (.inl ⟨rfl,fun _ => i,
    fun _ _ _ => Subsingleton.elim (α:=Fin 1) _ _,fun _ => e⟩)

theorem riseL (e : Enters X Y) (Z) : Enters (unary X) (pair Y Z) :=
  rise (us:=pairKids Y Z) (i:=0) e

theorem riseR (Y) (e : Enters X Z) : Enters (unary X) (pair Y Z) :=
  rise (us:=pairKids Y Z) (i:=1) e

theorem monoU (e : Enters X Y) : Enters (unary X) (unary Y) :=
  rise (us:=fun _ : Fin 1 => Y) (i:=0) e

theorem Same.up (h : Same X Y) : Same (unary X) (unary Y) :=
  ⟨monoU h.1,monoU h.2⟩

theorem up (e : Enters X Y) : Enters X (unary Y) := compose e (intoStem 1 _)

theorem monoStem (le : a ≤ b) (e : Enters X Y) : Enters (stem a X) (stem b Y) := by
  induction le with
  | refl =>
    induction a with
    | zero => exact e
    | succ a ih => exact monoU ih
  | step _ ih => exact up ih

theorem monoPath (le : a ≤ b) : Enters (path a) (path b) := monoStem le (ident _)

theorem monoCode {x y : Triple} (le : below x y) : Enters (code x) (code y) :=
  monoStem le.1 (monoPair (monoPath le.2.1) (monoPath le.2.2))

theorem unarySize (X) : (unary X).nodes.length = 1+X.nodes.length := stemSize 1 _

inductive Normal : Mono → Prop where
  | tip : Normal leaf
  | one {X} (x : Normal X) : Normal (unary X)
  | two {X Y} (x : Normal X) (y : Normal Y) : Normal (pair X Y)

theorem Normal.binary (x : Normal X) : BinaryCode X := by
  induction x with
  | tip => exact BinaryBudget.binaryLeaf
  | one _ h => exact BinaryBudget.binaryStem 1 h
  | two _ _ h k => exact BinaryBudget.binaryPair h k

theorem normalize (X : Mono) (h : BinaryCode X) : ∃ Y, Normal Y ∧ Same Y X := by
  obtain ⟨n,us,e,f⟩ := ExtraCap.Gain.unpack (real X)
  have eq : Same (graft 0 us) X :=
    ⟨(NativeBranches.exact ..).mpr f,(NativeBranches.exact ..).mpr e⟩
  have small (i) : (us i).nodes.length < X.nodes.length :=
    (ExtraCap.Gain.smaller us i).trans_le eq.size.le
  have sub (i) : BinaryCode (us i) := fun d => h (compose (enterChild _ us i d) eq.1)
  have bound : n < 3 := by
    by_contra! le
    apply h
    apply compose _ eq.1
    exact (constructorLaw ..).mpr (.inl ⟨rfl,Fin.castLE le,
      fun _ _ g => Fin.ext (congrArg (Fin.val (n:=n)) g),fun _ => leafAt _⟩)
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl
  · have d : us = Fin.elim0 := funext fun i => i.elim0
    rw [d] at eq
    exact ⟨leaf,.tip,eq⟩
  · obtain ⟨A,a,ea⟩ := normalize (us 0) (sub 0)
    have d : graft 0 us = unary (us 0) :=
      congrArg (graft 0) (funext fun i => congrArg us (Subsingleton.elim i 0))
    rw [d] at eq
    exact ⟨_,.one a,ea.up.trans eq⟩
  obtain ⟨A,a,ea⟩ := normalize (us 0) (sub 0)
  obtain ⟨D,b,eb⟩ := normalize (us 1) (sub 1)
  have d : graft 0 us = pair (us 0) (us 1) := by
    apply congrArg (graft 0)
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  rw [d] at eq
  exact ⟨_,.two a b,(ea.paired eb).trans eq⟩
termination_by X.nodes.length
decreasing_by all_goals exact small _

#print axioms normalize
end TreeThree.WeakTree
