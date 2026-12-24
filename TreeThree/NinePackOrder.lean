import TreeThree.NineDefs

/-! The distinguished arm in each code contains the marker. Its
embedding types distinguish an ordinary blue side from a second
copy of the opening tag. The other arms are all green. -/
namespace TreeThree.Nine.Pack
open NativeBranches FundingShapes EJ
open Shift (Clean Payload)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter main)
open EightFour (pairSize pairStem)

variable {w M A X Y : Bi} {n : Nat} {xs : Fin n → Bi}

def width : Pack w M → Nat
  | .plain (n:=k) _ _ _ => k
  | .side .. | .twin .. => 1

def head : Pack w M → Bi
  | .plain .. => M
  | .side X .. => pair M X
  | .twin .. => unary C (unary C M)

def tail : (f : Pack w M) → Fin f.width → Bi
  | .plain xs .. => xs
  | .side _ Y .. | .twin Y _ => fun _ => Y

theorem codeFrame (f : Pack w M) : f.code = frame f.head f.tail := by cases f <;> rfl

theorem pure (f : Pack w M) (i : Fin f.width) : ¬ Has (f.tail i) := by
  cases f with
  | plain xs clear _ => exact clear i
  | side _ _ _ _ _ c | twin _ c => exact c

theorem marker (f : Pack w M) : Enters M f.head := by
  cases f with
  | plain => exact EChain.self _
  | side => exact main _
  | twin => exact into (SevenArms.up _) (SevenArms.up _)

theorem blue (h : Marker M) (f : Pack w M) : Has f.code := by
  rw [codeFrame]
  exact into h.blue (into f.marker (main _))

theorem rise {X Y : Bi} (e : Enters X Y) : Enters (unary C X) (unary C Y) :=
  SevenArms.rise (xs:=fun _ : Fin 1 => Y) (i:=0) e

theorem below {A : Bi} (e : Enters (unary C A) (graft C xs)) : ∃ i, Enters A (xs i) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨i,d⟩
  · exact ⟨f 0,sub 0⟩
  exact ⟨i,into (SevenArms.up _) d⟩

theorem noParent (M : Bi) : ¬ Enters (unary C M) M := by
  intro e
  have l := EChain.mono e
  rw [T5.unarySize] at l
  omega

theorem noPairMark (avoid : ¬ Enters M X) :
    ¬ Enters (unary C (unary C M)) (pair M X) := by
  intro e
  obtain ⟨i,a⟩ := below e
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact noParent M a
  exact avoid (into (SevenArms.up _) a)

private theorem noTwin {k : Nat} {ys : Fin k → Bi}
    (big : 1 < k) (no : ¬ Enters (graft C ys) M) :
    ¬ Enters (graft C ys) (unary C (unary C M)) := by
  intro e
  obtain ⟨_,f⟩ := forcedDive _ _ _ _ big e
  obtain ⟨_,g⟩ := forcedDive _ _ _ _ big f
  exact no g

private theorem high (f : Pack w M) : Enters (unary C M) f.code := by
  rw [codeFrame]
  exact SevenArms.rise (xs:=arms f.head f.tail) (i:=0) f.marker

private theorem large (f : Pack w M) : ¬ Enters f.code M :=
  fun e => noParent M (into f.high e)

private theorem noSide (f : Pack w M) (avoid : ¬ Enters M X) :
    ¬ Enters f.code (pair M X) := by
  intro e
  cases f with
  | @plain n xs clear many =>
    obtain ⟨i,d⟩ := forcedDive _ _ _ _ (by omega : 2 < n+1) e
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact (plain (w:=w) (M:=M) xs clear many).large d
    exact avoid (into (main _) d)
  | side A Y _ _ _ _ =>
    exact noPairMark avoid (into (rise (pairStem M A)) (into (pairStem _ _) e))
  | twin Y _ =>
    exact noPairMark avoid (into (T5Wide.pairMark _ _) e)

private theorem outside (f g : Pack w M) : ¬ Enters f.code g.head := by
  cases g with
  | plain => exact f.large
  | side _ _ _ _ a _ => exact f.noSide a
  | twin =>
    have big : 1 < f.width + 1 := by
      cases f with
      | plain xs clear many => rw [width]; omega
      | side | twin => exact Nat.le_refl _
    have no := f.large
    rw [codeFrame] at no ⊢
    exact noTwin big no

private theorem compare (h : Marker M) {f g : Pack w M} (e : Enters f.code g.code) :
    Enters f.head g.head ∧ Fits f.tail g.tail := by
  have root : Fits (arms f.head f.tail) (arms g.head g.tail) := by
    rw [codeFrame,codeFrame] at e
    rcases (constructorLaw ..).mp e with ⟨_,a,inj,sub⟩|⟨i,d⟩
    · exact ⟨a,fun {_ _} => inj _ _,sub⟩
    rw [←frame,←codeFrame] at d
    cases i using Fin.cases with
    | zero => exact (outside f g d).elim
    | succ j => exact (g.pure j (into (blue h f) d)).elim
  have b := into h.blue f.marker
  exact ⟨ShiftOrder.head b g.pure root,MixedOrder.cancel
    (ShiftOrder.changeSide b g.pure root (EChain.self M))⟩

private theorem pairOrder (no : ¬ Enters M Y)
    (e : Enters (pair M X) (pair M Y)) : Enters X Y := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,d⟩
  · obtain ⟨g,_,sub⟩ := MixedOrder.cancel (z:=M)
      (xs:=fun _ : Fin 1 => X) (ys:=fun _ : Fin 1 => Y) ⟨f,fun {_ _} => inj _ _,sub⟩
    exact sub 0
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact (noParent M (into (pairStem M X) d)).elim
  exact (no (into (main _) d)).elim

private theorem liftFit {k : Nat} {ys : Fin k → Bi}
    (e : Enters X Y) (f : Fits xs ys) : Fits (arms X xs) (arms Y ys) := by
  obtain ⟨a,inj,sub⟩ := f
  refine ⟨Fin.cases 0 (fun i => (a i).succ),?_,?_⟩
  · intro i j eq
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact ((a j).succ_ne_zero eq.symm).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ((a i).succ_ne_zero eq).elim
      | succ j => exact congrArg Fin.succ (inj (Fin.succ_inj.mp eq))
  intro i
  cases i using Fin.cases with
  | zero => exact e
  | succ j => exact sub j

theorem reflect (h : Marker M) (_s : Payload w) {f g : Pack w M}
    (e : Enters f.code g.code) : Enters f.orig g.orig := by
  obtain ⟨headFit,rest⟩ := compare h e
  cases f with
  | plain xs _ _ =>
    cases g with
    | plain => exact frameEnter rest _
    | side | twin => exact frameEnter (ShiftOrder.skip rest _) _
  | side X Y _ _ _ _ =>
    cases g with
    | plain => exact (noParent M (into (pairStem M X) headFit)).elim
    | side _ _ _ _ no _ => exact frameEnter (liftFit (pairOrder no headFit) rest) _
    | twin =>
      exact (noTwin (by decide : 1 < 2) (M:=M)
        (ys:=arms M (fun _ : Fin 1 => X)) (fun d => noParent M (into (pairStem M X) d)) headFit).elim
  | twin =>
    cases g with
    | plain => exact (noParent M (into (SevenArms.up _) headFit)).elim
    | side _ _ _ _ no _ => exact (noPairMark no headFit).elim
    | twin => exact frameEnter (MixedOrder.add rest _) _

#print axioms blue
#print axioms reflect
end TreeThree.Nine.Pack
