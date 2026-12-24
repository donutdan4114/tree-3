import TreeThree.EightMultiDefs

/-! Basic properties of the multi-arm codes. -/

namespace TreeThree.Eight.Multi
open NativeBranches FundingShapes EJ
open EightCover (Candidate)
open T5 (arms frame)
open Shift (Clean Payload)
open EChain (tag)

variable {w A X Y : Bi} {u : Candidate} {n : Nat} {xs : Fin n → Bi}

private theorem stemFrame (z : Bi) (xs : Fin n → Bi) :
    Enters (unary C z) (frame z xs) :=
  SevenArms.rise (xs:=arms z xs) (i:=0) (EChain.self _)

theorem stem (_p : Payload w) (m : Multi w u) :
    Enters (unary C (unary B w)) m.orig := by
  cases m with
  | gb xs _ x _ => cases x <;> exact stemFrame _ _
  | bg => exact stemFrame _ _

theorem greenClean (h : ¬ Has A) : Clean A := by
  have g := DModel.limitedGreen h
  exact ⟨⟨g.1,g.2.1,fun e => h (into (hasRoot _) e)⟩,
    ⟨g.1,g.2.1,fun e => h (into (hasRoot _) e)⟩⟩

private theorem cleanFrame (h : Clean X) (k : ∀ i, Clean (xs i)) :
    Clean (frame X xs) := by
  have all (i) : Clean (arms X xs i) := by
    cases i using Fin.cases with
    | zero => exact h
    | succ j => exact k j
  exact ⟨T5.Good.node (fun i => (all i).1),T5.Good.node (fun i => (all i).2)⟩

theorem clean (_p : Payload w) (m : Multi w u) : Clean m.code := by
  cases m with
  | gb xs clear x _ =>
    exact cleanFrame (X:=bunch x) ⟨T5.Good.node (fun _ => T5Short.leafGood T5.chain),
      T5.Good.node (fun _ => T5Short.leafGood T5.stars)⟩ (fun i => greenClean (clear i))
  | bg _ xs ok _ _ =>
    exact cleanFrame (X:=tag 1) ⟨T5.Good.tiny T5.chain .marked,
      T5.Good.tiny T5.stars .marked⟩ ok

theorem marked (x : Option Bi) : Has (bunch x) :=
  rootChild (a:=fun _ : Fin (charge x + 1) => leaf B) 0

theorem blue (_p : Payload w) (m : Multi w u) : Has m.code := by
  cases m with
  | gb xs clear x _ => exact into (marked x) (MixedOrder.main xs)
  | bg _ xs _ _ _ => exact into (hasRoot _) (MixedOrder.main xs)

private theorem noBlue {r : Nat} {ys : Fin r → Bi}
    (h : ∀ i, ¬ Enters (tag 2) (ys i)) :
    ¬ Enters (tag 2) (graft C ys) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,d⟩
  · contradiction
  exact h i d

theorem avoid (_p : Payload w) (m : Multi w u) : ¬ Enters (tag 2) m.code := by
  have small {U : Bi} (h : U.nodes.length ≤ 2) : ¬ Enters (tag 2) U := by
    intro e
    have bound := (EChain.mono e).trans h
    rw [EChain.tagSize] at bound
    contradiction
  cases m with
  | gb xs clear x _ =>
    apply noBlue
    intro i
    cases i using Fin.cases with
    | zero =>
      exact noBlue (ys:=fun _ : Fin (charge x+1) => leaf B) (fun _ => small (U:=leaf B) (by decide))
    | succ j => exact fun e => clear j (into (hasRoot _) e)
  | bg _ xs _ _ h =>
    apply noBlue
    intro i
    cases i using Fin.cases with
    | zero => exact small (U:=tag 1) (by decide)
    | succ j => exact (h j).1

theorem bunchSize (x : Option Bi) : (bunch x).nodes.length = charge x + 2 := by
  rw [bunch,GoucherSize.sizeGraft]
  simp [show (leaf B).nodes.length = 1 from rfl,List.map_const']
  omega

private def weight (xs : Fin n → Bi) :=
  ((List.finRange n).map (fun i => (xs i).nodes.length)).sum

private theorem weightArm (A : Bi) (xs : Fin n → Bi) :
    weight (arms A xs) = A.nodes.length + weight xs := by
  simp only [weight,List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,T5.main,T5.slot,Function.comp_def,List.sum_cons]

private theorem frameSize (X : Bi) (xs : Fin n → Bi) :
    (frame X xs).nodes.length = 1 + (X.nodes.length + weight xs) := by
  rw [frame,GoucherSize.sizeGraft,←weight,weightArm]

theorem size (p : Payload w) (m : Multi w u) :
    m.code.nodes.length + 6 ≤ m.orig.nodes.length + 4 := by
  cases m with
  | gb xs clear x _ =>
    cases x <;> rw [code,orig,frameSize,frameSize,bunchSize,p.size,charge]
    · omega
    rw [weightArm]
    omega
  | bg _ xs ok _ _ =>
    rw [code,orig,frameSize,frameSize,p.size,EChain.tagSize]
    omega


private theorem below (one : ∀ i j, Has (xs i) → Has (xs j) → i=j)
    (e : Enters (Mixed.low A) (frame X xs)) :
    Enters (Mixed.low A) X ∨ ∃ i, Enters (Mixed.low A) (xs i) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,d⟩
  · have clash {i j : Fin (n+1)} (h : Has (arms X xs i)) (k : Has (arms X xs j))
        (ne : i ≠ j) : i = 0 ∨ j = 0 := by
      cases i using Fin.cases with
      | zero => exact .inl rfl
      | succ i =>
        cases j using Fin.cases with
        | zero => exact .inr rfl
        | succ j => exact (ne (congrArg Fin.succ (one i j h k))).elim
    have ne {i j : Fin 4} (h : i ≠ j) : f i ≠ f j := fun eq => h (inj _ _ eq)
    have a : Has (arms X xs (f 0)) := sub 0
    have b : Has (arms X xs (f 1)) := sub 1
    have c : Has (arms X xs (f 2)) := sub 2
    have ab := ne (i:=0) (j:=1) (by decide)
    have ac := ne (i:=0) (j:=2) (by decide)
    have bc := ne (i:=1) (j:=2) (by decide)
    rcases clash a b ab with h|h
    · rcases clash b c bc with k|k
      · exact (ab (h.trans k.symm)).elim
      exact (ac (h.trans k.symm)).elim
    rcases clash a c ac with k|k
    · exact (ab (k.trans h.symm)).elim
    exact (bc (h.trans k.symm)).elim
  cases i using Fin.cases with
  | zero => exact .inl d
  | succ j => exact .inr ⟨j,d⟩

private theorem reachBunch {x : Option Bi} (e : Enters (Mixed.low A) (bunch x)) :
    Enters A (leaf B) := by
  rcases (constructorLaw ..).mp e with ⟨_,_,_,sub⟩|⟨_,d⟩
  · exact sub (Fin.last 3)
  exact into (MixedLow.insert _) d

theorem reach (p : Payload w) (m : Multi w u) (b : Has A)
    (e : Enters (Mixed.low A) m.code) : Enters A m.orig := by
  have through : Enters A (leaf B) → Enters A m.orig := fun h =>
    into h (into (hasRoot _) (into (SevenArms.up _) (stem p m)))
  cases m with
  | gb xs clear x _ =>
    rcases below (xs:=xs) (X:=bunch x) (fun i _ h _ => (clear i h).elim) e with d|⟨i,d⟩
    · exact through (reachBunch d)
    exact (clear i (into b (into (MixedLow.insert A) d))).elim
  | bg _ xs _ one _ =>
    rcases below (X:=tag 1) one e with d|⟨i,d⟩
    · exact (tooBig b (X:=tag 1) (by decide) d).elim
    exact into (MixedLow.insert _) (into d (rootChild (a:=arms (unary B w) xs) i.succ))

#print axioms stem
#print axioms blue
#print axioms clean
#print axioms avoid
#print axioms size
#print axioms reach
end TreeThree.Eight.Multi
