import TreeThree.GreensShape

/-! Comparing the two orderings after the forced seventh move.
An extra large tag at a target root acts on a pure side forest exactly
like its green payload. Paying for one extra copy of that payload at
the source removes the difference between the two orders. -/
namespace TreeThree.Spare
open NativeBranches FundingShapes EJ
open T5 (frame arms)
open MixedOrder (Fits)
variable {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi} {z w : Bi}

theorem child (w : Bi) : Enters w (unary B w) := by
  apply (NativeBranches.exact ..).mpr
  apply BinaryNative.whole.mp
  exact (StandardTree.nativeMatchOrDive ..).mpr
    (.inr ⟨NativeGraft.child B (fun _ : Fin 1 => w) 0,
      (NativeGraft.childMaps B (fun _ : Fin 1 => w) 0).1⟩)

theorem pureSide {x : Bi} (clear : ¬ Has x) :
    Enters x (unary B w) ↔ Enters x w := by
  refine ⟨?_,fun e => into e (child w)⟩
  intro e
  have free : ¬ Enters OpeningAD.first x ∧ ¬ Enters OpeningAD.second x :=
    ⟨(DModel.limitedGreen clear).1,(DModel.limitedGreen clear).2.1⟩
  have pull {U : Small.Bi} {V : Bi} (no : ¬ Enters V x) (h : Small.E (real V) U) :
      ¬ Small.E U (real x) :=
    fun q => no ((NativeBranches.exact ..).mpr (ProfileTrees.law.trans h q))
  have a : ¬ Small.E OpeningHC.D.1 (real x) := by
    apply pull free.1
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  have b : ¬ Small.E OpeningHC.D.2 (real x) := by
    apply pull free.2
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  obtain ⟨u,f,g,_⟩ := DModel.general a b
  have h := (NativeBranches.exact ..).mpr f
  have k := (NativeBranches.exact ..).mpr g
  cases u with
  | bare | blue => exact (clear (into (hasRoot _) k)).elim
  | one xs =>
    rcases (constructorLaw ..).mp (into k e) with ⟨bad,_⟩|⟨_,d⟩
    · contradiction
    exact into h d

theorem replace (clear : ∀ i, ¬ Has (xs i)) :
    Fits xs (arms (unary B w) ys) ↔ Fits xs (arms w ys) := by
  have iff (i : Fin n) (j : Fin (m+1)) :
      Enters (xs i) (arms (unary B w) ys j) ↔ Enters (xs i) (arms w ys j) := by
    cases j using Fin.cases with
    | zero => exact pureSide (clear i)
    | succ j => exact Iff.rfl
  constructor
  · rintro ⟨f,h,k⟩
    exact ⟨f,h,fun i => (iff i _).mp (k i)⟩
  rintro ⟨f,h,k⟩
  exact ⟨f,h,fun i => (iff i _).mpr (k i)⟩

theorem double (sz : z.nodes.length = 4) (blue : Has z) (pureY : ∀ i, ¬ Has (ys i)) :
    Enters (frame z xs) (frame z (arms z ys)) ↔ Fits xs (arms z ys) := by
  refine ⟨?_,fun e => MixedOrder.frameEnter e z⟩
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,d⟩
  · exact MixedOrder.cancel (z:=z) ⟨f,fun {_ _} => inj _ _,sub⟩
  cases i using Fin.cases with
  | zero => exact (MixedOrder.larger sz xs d).elim
  | succ i =>
    cases i using Fin.cases with
    | zero => exact (MixedOrder.larger sz xs d).elim
    | succ j => exact (pureY j (into blue (into (MixedOrder.main _) d))).elim

theorem criterion (sz : (unary B w).nodes.length = 4) (pureX : ∀ i, ¬ Has (xs i))
    (pureY : ∀ i, ¬ Has (ys i)) :
    Enters (frame (unary B w) xs) (frame (unary B w) (arms (unary B w) ys)) ↔
      Fits xs (arms w ys) := (double sz (hasRoot _) pureY).trans (replace pureX)

theorem paid (sz : (unary B w).nodes.length = 4) (green : ¬ Has w)
    (pureX : ∀ i, ¬ Has (xs i)) (pureY : ∀ i, ¬ Has (ys i)) :
    Enters (frame (unary B w) (arms w xs)) (frame (unary B w) (arms (unary B w) ys)) ↔
      Fits xs ys := by
  have clear (i : Fin (n+1)) : ¬ Has (arms w xs i) := by
    cases i using Fin.cases with
    | zero => exact green
    | succ j => exact pureX j
  exact (criterion sz clear pureY).trans ⟨MixedOrder.cancel,fun e => MixedOrder.add e w⟩

theorem price (sz : (unary B w).nodes.length = 4) (xs : Fin n → Bi) :
    (frame (unary B w) (arms w xs)).nodes.length =
      (frame (unary B w) xs).nodes.length + 3 := by
  have len : w.nodes.length = 3 := by
    rw [unary,GoucherSize.sizeGraft] at sz
    simp [List.finRange,List.ofFn_succ] at sz
    omega
  rw [T5.frameSize sz,T5.frameSize sz]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,T5.main,T5.slot,Function.comp_def,len,List.sum_cons]
  omega

/-- A side with three green vertices can use a spare tag exactly
when it enters the tag's green payload. -/
theorem one {x : Bi} (sz : (unary B w).nodes.length = 4) (pureX : ¬ Has x) :
    Enters (T5.pair (unary B w) x) (T5.pair (unary B w) (unary B w)) ↔ Enters x w := by
  have iff := criterion (xs:=fun _ : Fin 1 => x) (ys:=fun i : Fin 0 => i.elim0)
    sz (fun _ => pureX) (fun i => i.elim0)
  have eq (q : Bi) : arms q (fun i : Fin 0 => i.elim0) = fun _ : Fin 1 => q := by
    funext i
    have ei : i = 0 := Subsingleton.elim (α:=Fin 1) i 0
    rw [ei]
    rfl
  rw [eq,eq] at iff
  refine iff.trans ⟨?_,fun e => ⟨id,Function.injective_id,fun _ => e⟩⟩
  rintro ⟨_,_,h⟩
  exact h 0

open T5 (pair forkTop)
open DPrelude (green)
open EJPrelude (M blocker)

private theorem reject {x y : Bi}
    (h : Alphabet.fits (Patterns.realize x) (Patterns.realize y) = false) :
    ¬ Enters x y := by
  rw [Patterns.realize_eq,Patterns.realize_eq] at h
  exact fun e => Bool.false_ne_true (h.symm.trans (Alphabet.fits_iff.mpr ((NativeBranches.exact ..).mp e)))

/-- The two payload substitutions lose opposite comparisons. These
are embedding tests between the displayed trees, not optimality claims. -/
theorem opposite :
    Enters (pair (M 2) (green 2)) (pair (M 2) (M 2)) ∧
    ¬ Enters (pair blocker (green 2)) (pair blocker blocker) ∧
    Enters (pair blocker forkTop) (pair blocker blocker) ∧
    ¬ Enters (pair (M 2) forkTop) (pair (M 2) (M 2)) := by
  have c : ¬ Has (green 2) := reject (by decide +kernel)
  have f : ¬ Has forkTop := reject (by decide +kernel)
  have a := one (w:=green 2) rfl c
  have b := one (w:=forkTop) rfl c
  have d := one (w:=forkTop) rfl f
  have e := one (w:=green 2) rfl f
  exact ⟨a.mpr (EChain.self _),fun h => reject (x:=green 2) (y:=forkTop) (by decide +kernel) (b.mp h),
    d.mpr (EChain.self _),fun h => reject (x:=forkTop) (y:=green 2) (by decide +kernel) (e.mp h)⟩

#print axioms opposite
#print axioms criterion
#print axioms paid
#print axioms price
end TreeThree.Spare
