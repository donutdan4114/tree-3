import TreeThree.FourLabels
import TreeThree.FifthClocks
import TreeThree.BoostWindow

/-! Intersect the bounded-terminal calculation at turn six with all prior
upper bounds. The strict gain is proved on the lower side only. -/
namespace TreeThree.FourLabels
open TreeResearch GlobalExchange Small Opening OpeningLift Upper
open DGoal (F L)
open DModel (Obj raw)
open PayloadCode (Free Ordered)
open NativeBranches (real)
open OpeningHC (D)
open FriedmanOrderBridge (TREE)

private theorem translate {p Y : Bi} (m : Fifth.Follow p Y) {n} {xs : List Bi}
    (legal : TreeLegal n xs) (adm : ∀ T∈xs, Fifth.allowed anyTree p Y T) :
    ∃ ys, Legal Emb cost n ys ∧ ys.length = xs.length ∧
      ∀ z ∈ ys, ∃ T ∈ xs, ∃ a : Obj, z = write a ∧ Free p a ∧ Free Y a ∧ E (real (raw a)) T := by
  induction xs generalizing n with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    obtain ⟨⟨⟨_,no1,no2⟩,no⟩,extra⟩ := adm T (.head _)
    obtain ⟨a,⟨f⟩,back,sz⟩ := DModel.general no1 no2
    have free : Free p a := by
      rintro ⟨e⟩
      obtain ⟨k⟩ := back
      exact no ⟨k.comp e⟩
    have freeY : Free Y a := by
      rintro ⟨e⟩
      obtain ⟨k⟩ := back
      exact extra ⟨k.comp e⟩
    obtain ⟨ys,ok,len,trace⟩ := ih legal.2.2 (fun S h => adm S (.tail _ h))
    refine ⟨write a :: ys,⟨?_,?_,ok⟩,by simp [len],?_⟩
    · exact (size a).trans (sz.le.trans legal.1)
    · intro z h cmp
      obtain ⟨S,k,b,rfl,hb,_,⟨g⟩⟩ := trace z h
      have ordered : Ordered p := fun ha hb ax ay le => PayloadOrder.reflect (Fifth.ok m).1 ha hb ax ay le
      obtain ⟨e⟩ := (NativeBranches.exact ..).mp (reflect ordered free hb cmp)
      exact legal.2.1 S k ⟨g.comp (e.comp f)⟩
    intro z h
    rcases List.mem_cons.mp h with rfl|k
    · exact ⟨T,.head _,a,rfl,free,freeY,back⟩
    obtain ⟨S,u,t⟩ := trace z k
    exact ⟨S,.tail _ u,t⟩

theorem sequence {p Y : Bi} (m : Fifth.Follow p Y) :
    Sequence language 6 (Fifth.value anyTree p Y) := by
  obtain ⟨xs,ok,h,len⟩ := (peakSpec 6 (Fifth.allowed anyTree p Y)).1
  obtain ⟨ys,leg,eq,tr⟩ := translate m ok h
  refine ⟨ys,leg,?_,eq.trans len⟩
  intro z k
  obtain ⟨_,_,a,rfl,pa,ya,_⟩ := tr z k
  exact valid m pa ya

theorem cap : TREE 3 + 1 ≤ Trim.bound language 6 := by
  have f := Trim.cap (sequence (p:=F) (Y:=Fifth.chain5) (.inl ⟨rfl,rfl⟩))
  have l := Trim.cap (sequence (p:=L) (Y:=Fifth.stars5) (.inr ⟨rfl,rfl⟩))
  rw [Fifth.tree]
  omega

def limit := min PayloadBound.limit (Trim.bound language 6 - 1)
def top := Bracket.last limit
def middle := ClockMath.back ClockMath.binary top
def first := ClockMath.back ClockMath.ternary middle

theorem upper : TREE 3 ≤ limit :=
  Nat.le_min.mpr ⟨PayloadBound.upper,by have := cap; omega⟩

open Bracket

theorem interval :
    BoostWindow.uLow ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ top ∧ top ≤ PhaseBounds.uHigh := by
  have h := upper
  have old : limit ≤ PayloadBound.limit := Nat.min_le_left _ _
  have c : 8 ≤ TREE 3 := enough.trans BandTail.lower
  have below := inverse (by omega : 7 ≤ limit) (TREEn.u 0)
  have fit := (inverse (by omega : 7 ≤ limit) top).mpr (Nat.le_refl _)
  exact ⟨BoostWindow.floorU,below.mp (formula ▸ h),
    (inverse (by omega : 7 ≤ PayloadBound.limit) top).mp (fit.trans old)⟩

theorem windows :
    (BoostWindow.wLow ≤ MultiOrder.W 0 ∧ MultiOrder.W 0 ≤ first ∧ first ≤ PhaseBounds.wHigh) ∧
    (BoostWindow.vLow ≤ BinarySplit.v 0 ∧ BinarySplit.v 0 ≤ middle ∧ middle ≤ PhaseBounds.vHigh) ∧
    (BoostWindow.uLow ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ top ∧ top ≤ PhaseBounds.uHigh) := by
  have h := interval.2.2
  obtain ⟨a,b⟩ := PhaseBounds.backward interval.2.1
  have mv : middle ≤ PhaseBounds.vHigh :=
    (ClockMath.binaryInv _ _).mp (((ClockMath.binaryInv top middle).mpr (Nat.le_refl _)).trans h)
  have mw : first ≤ PhaseBounds.wHigh :=
    (ClockMath.ternaryInv _ _).mp (((ClockMath.ternaryInv middle first).mpr (Nat.le_refl _)).trans mv)
  exact ⟨⟨BoostWindow.windows.1.1,b,mw⟩,⟨BoostWindow.windows.2.1.1,a,mv⟩,interval⟩

theorem bounds :
    score PhaseBounds.uLow < score BoostWindow.uLow ∧
    BoostNext.count + GoucherRuns.weak BoostNext.count ≤ score BoostWindow.uLow ∧
    score BoostWindow.uLow ≤ TREE 3 ∧ TREE 3 ≤ score top ∧
    score top ≤ score PhaseBounds.uHigh ∧ score top ≤ limit ∧ limit ≤ PayloadBound.limit := by
  have h : 8 ≤ limit := enough.trans (BandTail.lower.trans upper)
  exact ⟨BoostWindow.strictScore,BoostWindow.bounds.2.1,BoostWindow.bounds.2.2.2.1,
    by rw [formula]; exact mono interval.2.1,mono interval.2.2,
    (inverse (by omega : 7 ≤ limit) top).mpr (Nat.le_refl _),Nat.min_le_left _ _⟩

theorem packed : TREE 3 = Packed.value (score top) := by
  apply Packed.formula
  rw [←FriedmanOrderBridge.TREE_eq_native]
  exact bounds.2.2.2.1

#print axioms sequence
#print axioms cap
#print axioms windows
#print axioms bounds
#print axioms packed
end TreeThree.FourLabels
