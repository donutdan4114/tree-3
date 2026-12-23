import TreeThree.PayloadCode
import TreeThree.PayloadOrder
import TreeThree.DTwo
import TreeThree.FanWindow

/-! A common upper expression after the two possible fourth moves.
No assertion that either maximum attains this relaxed expression. -/
namespace TreeThree.PayloadBound
open TreeResearch GlobalExchange Small Opening OpeningLift Upper
open DGoal (F L)
open DModel (Obj raw)
open PayloadCode
open NativeBranches (real)
open OpeningHC (D)
open FriedmanOrderBridge (TREE)

private theorem translate {p : Bi} (m : p = F ∨ p = L) {n} {xs : List Bi}
    (legal : TreeLegal n xs) (adm : ∀ T∈xs, after anyTree D T ∧ ¬ E p T) :
    ∃ ys, Legal Emb cost n ys ∧ ys.length = xs.length ∧
      ∀ z ∈ ys, ∃ T ∈ xs, ∃ a : Obj, z = write a ∧ Free p a ∧ E (real (raw a)) T := by
  induction xs generalizing n with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    obtain ⟨⟨_,no1,no2⟩,no⟩ := adm T (.head _)
    obtain ⟨a,⟨f⟩,back,sz⟩ := DModel.general no1 no2
    have free : Free p a := by
      rintro ⟨e⟩
      obtain ⟨k⟩ := back
      exact no ⟨k.comp e⟩
    obtain ⟨ys,ok,len,trace⟩ := ih legal.2.2 (fun S h => adm S (.tail _ h))
    refine ⟨write a :: ys,⟨?_,?_,ok⟩,by simp [len],?_⟩
    · rw [PayloadCode.size,sz]
      exact legal.1
    · intro z h cmp
      obtain ⟨S,k,b,rfl,hb,⟨g⟩⟩ := trace z h
      have ordered : Ordered p := fun ha hb ax ay le => PayloadOrder.reflect m ha hb ax ay le
      obtain ⟨e⟩ := (NativeBranches.exact ..).mp (PayloadCode.reflect ordered free hb cmp)
      exact legal.2.1 S k ⟨g.comp (e.comp f)⟩
    intro z h
    rcases List.mem_cons.mp h with rfl|k
    · exact ⟨T,.head _,a,rfl,free,back⟩
    obtain ⟨S,u,t⟩ := trace z k
    exact ⟨S,.tail _ u,t⟩

theorem sequence {p : Bi} (m : p = F ∨ p = L) :
    Sequence language 5 (DFour.nextAt anyTree p) := by
  obtain ⟨xs,ok,h,len⟩ := (peakSpec 5 (fun T => after anyTree D T ∧ ¬ E p T)).1
  obtain ⟨ys,leg,eq,tr⟩ := translate m ok h
  refine ⟨ys,leg,?_,eq.trans len⟩
  intro z k
  obtain ⟨_,_,a,rfl,_⟩ := tr z k
  exact PayloadCode.valid a

theorem cap : TREE 3 + 1 ≤ Trim.bound language 5 := by
  obtain ⟨p,m,_,_,_,_,eq⟩ := DTwo.joint
  have h := Trim.cap (sequence m)
  omega

def limit := min SingleCeiling.limit (Trim.bound language 5 - 1)
def top := Bracket.last limit

theorem upper : TREE 3 ≤ limit := Nat.le_min.mpr ⟨OpeningOne.upper,by have := cap; omega⟩

open Bracket

theorem interval :
    FanWindow.low ≤ TREEn.u 0 ∧ TREEn.u 0 ≤ top ∧ top ≤ Window.top := by
  have h := upper
  have old : limit ≤ SingleCeiling.limit := Nat.min_le_left _ _
  have c : 8 ≤ TREE 3 := enough.trans BandTail.lower
  have below := inverse (by omega : 7 ≤ limit) (TREEn.u 0)
  have fit := (inverse (by omega : 7 ≤ limit) top).mpr (Nat.le_refl _)
  refine ⟨FanWindow.interval.2.1,below.mp (formula ▸ h),?_⟩
  exact (inverse (by omega : 7 ≤ SingleCeiling.limit) top).mp (fit.trans old)

theorem bounds :
    FanGuard.count + GoucherRuns.weak FanGuard.count ≤ Bracket.score FanWindow.low ∧
    Bracket.score FanWindow.low ≤ TREE 3 ∧ TREE 3 ≤ Bracket.score top ∧
    Bracket.score top ≤ Bracket.score Window.top ∧ Bracket.score top ≤ limit ∧
    limit ≤ SingleCeiling.limit := by
  have c : 8 ≤ limit := enough.trans (BandTail.lower.trans upper)
  obtain ⟨lo,hi,tight⟩ := interval
  refine ⟨FanWindow.bounds.2.1,?_,?_,mono tight,?_,Nat.min_le_left _ _⟩
  · rw [formula]; exact mono lo
  · rw [formula]; exact mono hi
  exact (inverse (by omega : 7 ≤ limit) top).mpr (Nat.le_refl _)

theorem packed : TREE 3 = Packed.value (Bracket.score top) := by
  apply Packed.formula
  rw [←FriedmanOrderBridge.TREE_eq_native]
  exact bounds.2.2.1

#print axioms sequence
#print axioms cap
#print axioms interval
#print axioms bounds
#print axioms packed
end TreeThree.PayloadBound
