import TreeThree.NineMixMatch
import TreeThree.NinePurePrefix
import TreeThree.NineCoverDefs

/-! A single comparison target covers five pairs of arms.
All pure forests are kept intact under a fresh blue branch.
Ordinary blue sides acquire a second blue vertex. -/
namespace TreeThree.NineMix
open NativeBranches FundingShapes EJ
open Shift (Clean Payload)
open T5 (frame arms pair)
open MixedOrder (Fits main frameEnter)
open Small (E hit)
open DModel (raw view)
open Nine (Allowed)

variable {w X A : Bi} {p q T : Small.Bi} {n : Nat} {xs : Fin n → Bi}

def key := unary C (unary B (leaf C))
def tag (X : Bi) := pair (leaf B) X
def fixed : Fin 1 → Bi := fun _ => guardTree
def target (z : Bi) := frame z (arms key fixed)
def Remain (p q : Small.Bi) (w : Bi) (T : Small.Bi) :=
  Allowed p q w T ∧ ¬ E (real (target (unary B w))) T

theorem tagClean (c : Clean X) : Clean (tag X) := Nine.cleanPair Eight.cleanB c
theorem tagBlue (X : Bi) : Has (tag X) := T5Wide.pairMark _ _
theorem fixedClear (i) : ¬ Has (fixed i) := guardClear

inductive Form (w : Bi) where
  | clean (X : Bi) (blue : Has X) (ok : Clean X)
  | root
  | plain {n : Nat} (xs : Fin n → Bi) (clear : ∀ i, ¬ Has (xs i))
  | twin {n : Nat} (xs : Fin n → Bi) (clear : ∀ i, ¬ Has (xs i)) (le : n ≤ 1)
  | side {n : Nat} (xs : Fin n → Bi) (clear : ∀ i, ¬ Has (xs i)) (le : n ≤ 1)
      (X : Bi) (blue : Has X) (ok : Clean X) (avoid : Enters key X → ¬ Fits fixed xs)

def Form.old : Form w → Bi
  | .clean X .. => X
  | .root => unary B w
  | .plain xs .. => frame (unary B w) xs
  | .twin xs .. => frame (unary B w) (arms (unary B w) xs)
  | .side xs _ _ X .. => frame (unary B w) (arms X xs)

def Form.out : Form w → Bi
  | .clean X .. => Mixed.low X
  | .root => unary B w
  | .plain xs .. => frame (unary B w) (arms (package xs) fixed)
  | .twin xs .. => frame (unary B w) (arms (unary B w) xs)
  | .side xs _ _ X .. => frame (unary B w) (arms (tag X) xs)

private theorem frameSize (X : Bi) (xs : Fin n → Bi) :
    (frame X xs).nodes.length =
      1 + (X.nodes.length + ((List.finRange n).map (fun i => (xs i).nodes.length)).sum) := by
  rw [frame,GoucherSize.sizeGraft]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,T5.main,T5.slot,Function.comp_def,List.sum_cons]

private theorem armSize (z X : Bi) (xs : Fin n → Bi) :
    (frame z (arms X xs)).nodes.length = 1 + (z.nodes.length +
      (X.nodes.length + ((List.finRange n).map (fun i => (xs i).nodes.length)).sum)) := by
  rw [frameSize]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,T5.main,T5.slot,Function.comp_def,List.sum_cons]

theorem fee (i : Form w) : i.out.nodes.length ≤ i.old.nodes.length + 9 := by
  cases i with
  | clean => rw [Form.out,Form.old,MixedLow.size]; omega
  | root | twin => exact Nat.le_add_right _ _
  | plain xs clear =>
    have eq : ((List.finRange 1).map (fun i => (fixed i).nodes.length)).sum = 4 := rfl
    rw [Form.out,Form.old,armSize,package,frameSize,frameSize,eq,
      show mark.nodes.length = 4 from rfl]
    omega
  | side =>
    rw [Form.out,Form.old,armSize,armSize,tag,EightFour.pairSize,
      show (leaf B).nodes.length = 1 from rfl]
    omega

theorem valid (r : Shift.Order p q w) (i : Form w) : Allowed p q w (real i.out) := by
  cases i with
  | clean X b c =>
    refine ⟨EightFour.lowValid r c b,fun e => (EightFour.lowClean c).avoid r.payload ?_⟩
    exact into (main _) ((NativeBranches.exact ..).mpr
      (show E (real (EightCover.shape (unary B w) .bgg)) (real (Mixed.low X)) from e))
  | root =>
    refine ⟨ShiftGood.valid r .root,fun e => ?_⟩
    exact MixedOrder.larger r.payload.size _ ((NativeBranches.exact ..).mpr e)
  | plain xs k => exact NineTime.blue r (packageBlue xs) (.inl (packageClean k)) fixedClear (by decide)
  | twin xs k le => exact NineTime.blue r (hasRoot _) (.inr rfl) k le
  | side xs k le X _ c _ => exact NineTime.blue r (tagBlue X) (.inl (tagClean c)) k le

private theorem lim (s : Payload w) (ok : Clean X ∨ X = unary B w) (k : ∀ i, ¬ Has (xs i)) :
    ∀ i, Enters (unary B w) (arms X xs i) → Enters (arms X xs i) (unary B w) := by
  intro i e
  cases i using Fin.cases with
  | zero =>
    rcases ok with c|rfl
    · exact (c.avoid s e).elim
    exact EChain.self _
  | succ i => exact (k i (into (hasRoot _) e)).elim

theorem separate (s : Payload w) (i : Form w) (m : A ∈ NinePurePrefix.front (unary B w)) :
    ¬ Enters A i.out := by
  cases i with
  | clean _ _ c => exact NinePurePrefix.clean s m (EightFour.lowClean c)
  | root => exact NinePurePrefix.root s m
  | plain xs k =>
    exact NinePurePrefix.two s m (by decide : 1+1 ≤ 2) (lim s (.inl (packageClean k)) fixedClear)
  | twin xs k le =>
    exact NinePurePrefix.two s m (Nat.succ_le_succ le) (lim s (.inr rfl) k)
  | side xs k le _ _ c _ =>
    exact NinePurePrefix.two s m (Nat.succ_le_succ le) (lim s (.inl (tagClean c)) k)

end TreeThree.NineMix
