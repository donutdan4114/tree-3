import TreeThree.EightLow

/-! Compress a turn-nine continuation that already avoids the pair
with K. The image only needs the fourth move's exclusions, since the
intermediate prefix will be replaced. -/
namespace TreeThree.Eight
open NativeBranches FundingShapes EJ
open T5 (Setup Good arms frame pair)
open Shift (Clean Payload)
open Small (E)
open DModel (raw view)
open ShiftReplay (Moves)

inductive Item (w K : Bi) where
  | low (A : Bi) (blue : Has A) (clean : Clean A)
  | bare
  | high (f : Frame (unary B w) K)

variable {p q Y T : Small.Bi} {w K a y A : Bi}

def Item.before : Item w K → Bi
  | .low X _ _ => X
  | .bare => unary B w
  | .high f => f.orig

noncomputable def Item.after : Item w K → Bi
  | .low X _ _ => Mixed.low X
  | .bare => pair (unary B w) K
  | .high f => pair (unary B w) f.pack

def Remain (p Y : Small.Bi) (w K : Bi) (T : Small.Bi) :=
  Moves p Y w T ∧ ¬ E (real (pair (unary B w) K)) T

theorem classify (r : Shift.Order p Y w) (h : Remain p Y w K T) :
    ∃ i : Item w K, Same i.before (raw (view T)) := by
  rcases ShiftClass.classify r h.1 with ⟨clear,_⟩|⟨u,e⟩
  · exact ⟨.low _ (DModel.mark h.1.1.1.1.1) clear,EChain.self _,EChain.self _⟩
  cases u with
  | root => exact ⟨.bare,e⟩
  | plain xs green => exact ⟨.high ⟨_,xs,green,.empty⟩,e⟩
  | twin xs green => exact ⟨.high ⟨_,xs,green,.extra⟩,e⟩
  | side xs green X blue clean =>
    have no : ¬ Enters K X := by
      intro cmp
      have test : Enters (pair (unary B w) K) (frame (unary B w) (arms X xs)) :=
        MixedOrder.frameEnter ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _,fun _ => cmp⟩ _
      exact h.2 (ProfileTrees.law.trans ((NativeBranches.exact ..).mp (into test e.1))
        (DModel.original h.1.1.1.1.1).2)
    exact ⟨.high ⟨_,xs,green,.normal X blue no (clean.avoid r.payload)⟩,e⟩

private theorem green (h : ¬ Has A) : Good a A := by
  have g := DModel.limitedGreen h
  exact ⟨g.1,g.2.1,fun e => h (into (hasRoot _) e)⟩

theorem down {D : Bi} (g : Good a D) (e : Enters A D) : Good a A :=
  ⟨fun h => g.1 (into h e),fun h => g.2.1 (into h e),fun h => g.2.2 (into h e)⟩

theorem packed (s : Setup p q a (unary B w) y) (hk : Good a K)
    (f : Frame (unary B w) K) (good : Good a f.orig) : Good a f.pack := by
  have ok : f.side.OK a := by
    rw [Frame.orig] at good
    cases eq : f.side with
    | empty | extra => trivial
    | normal m _ _ _ =>
      rw [eq] at good
      exact down good (rootChild (a:=arms (unary B w) (arms m f.xs)) (Fin.succ 0))
  apply Good.node
  intro i
  cases i using Fin.cases with
  | zero => exact hk
  | succ i =>
    cases i using Fin.cases with
    | zero => exact Slot.good hk (T5Short.leafGood s) ok
    | succ i => exact green (f.pure i)

theorem eligible (s : Setup p q a (unary B w) y) (hk : Good a K)
    (i : Item w K) (g : Good a i.before) : DGoal.Eligible p (real i.after) := by
  cases i with
  | low => exact MixedLow.good s g
  | bare => exact (T5.readyAt s (SevenCode.goodPair s.tag hk) (T5Wide.pairMark _ _)).1
  | high f =>
    exact (T5.readyAt s (SevenCode.goodPair s.tag (packed s hk f g)) (T5Wide.pairMark _ _)).1

theorem tiny (sz : K.nodes.length = 3) (zt : (unary B w).nodes.length = 4) :
    ¬ Enters (unary B w) K := by
  intro e
  have := EChain.mono e
  omega

#print axioms classify
#print axioms packed
#print axioms eligible
end TreeThree.Eight
