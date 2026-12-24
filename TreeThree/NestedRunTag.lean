import TreeThree.TwinRunArithmetic

/-! A branching marker resists all unary stems. The three sides are
the free tree with a long stem, the marker with a shorter stem, and
the bare marker. -/
namespace TreeThree.NestedRun
open TreeResearch GlobalExchange
open NativeBranches (Enters)
open FundingShapes (Bi B C leaf unary stem)
open EJ (Has into)
open T5 (frame pair arms)
open Shift (Payload)
open Band (Play)
open GoucherRuns (weak weakGrow)
open MarkerGrowth (iterate)
open WidthBoost (Wide Width pad padLength padOrder)
open TwinRun (marker)

variable {p Y : Small.Bi} {w D E U V X Z : Bi} {t k x d e : Nat} {A F : Tree 1}


noncomputable def tag (A : Tree 1) := pair (marker A) (leaf C)

theorem tagSize (A : Tree 1) : (tag A).nodes.length = A.n+2 := by
  rw [tag,EightFour.pairSize,TwinRun.size,show (leaf C).nodes.length = 1 by rfl]
  omega

theorem tagGreen (A : Tree 1) : ¬ Has (tag A) := by
  intro h
  obtain ⟨i,b⟩ := EJ.hasNode.mp h
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact TwinRun.green A b
  exact Eight.green b

theorem tagOrder (h : Enters (tag A) (tag F)) : Nonempty (Embedding A F) := by
  apply TwinRun.reflect
  have any (i : Fin 2) : Enters (arms (marker F) (fun _ : Fin 1 => leaf C) i) (marker F) := by
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact EChain.self _
    exact DModel.green (TwinRun.green F)
  rcases (NativeBranches.constructorLaw ..).mp h with ⟨_,g,_,sub⟩|⟨i,sub⟩
  · exact into (sub 0) (any (g 0))
  exact into (T5Wide.pairMark _ _) (into sub (any i))

theorem peel (h : Enters (tag A) (pad 1 d X)) : Enters (tag A) X := by
  change Enters (tag A) (stem C d X) at h
  induction d with
  | zero => exact h
  | succ d ih =>
    obtain ⟨_,sub⟩ := NativeBranches.forcedDive _ _ _ _ (by decide : 1 < 2) h
    exact ih sub

theorem greenPad (g : ¬ Has X) (d : Nat) : ¬ Has (pad 1 d X) := by
  change ¬ Has (stem C d X)
  induction d with
  | zero => exact g
  | succ d ih =>
    intro h
    obtain ⟨_,b⟩ := EJ.hasNode.mp h
    exact ih b

def sides (D : Bi) (d : Nat) (X : Bi) : Fin 3 → Bi :=
  arms (pad 1 (D.nodes.length+d) X) (arms (pad 1 d D) (fun _ : Fin 1 => D))

def code (w D : Bi) (d : Nat) (X : Bi) := frame (unary B w) (sides D d X)

theorem size (s : Payload w) (D X : Bi) (d : Nat) :
    (code w D d X).nodes.length = X.nodes.length+5+3*D.nodes.length+2*d := by
  rw [code,T5.frameSize s.size]
  change 5+((pad 1 (D.nodes.length+d) X).nodes.length +
    ((pad 1 d D).nodes.length + (D.nodes.length+0))) = _
  rw [padLength,padLength]
  omega

theorem trio (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem clear (g : ¬ Has D) (c : ¬ Has X) (d : Nat) (i) : ¬ Has (sides D d X i) := by
  rcases trio i with rfl|rfl|rfl
  · exact greenPad c _
  · exact greenPad g _
  exact g

theorem wide (r : Shift.Order p Y w) (g : ¬ Has D) (c : ¬ Has X) (d : Nat) :
    WidthBoost.Allowed p Y w (code w D d X) ∧ Width w 3 (code w D d X) := by
  have a := clear g c d
  exact ⟨WidthBoost.tagGood (NineQuad.pure r a) (MixedOrder.main _),_,EightGreen.noTag a,rfl⟩

theorem markerOrder (s : Payload w) (c : ¬ Has Z)
    (h : Enters (code w (tag A) d X) (code w (tag F) e Z)) : Nonempty (Embedding A F) := by
  obtain ⟨f,inj,sub⟩ := MixedOrder.frameMatch s.size
    (EightGreen.noTag (clear (tagGreen F) c e)) h
  by_contra bad
  have forced (i) (l : Enters (tag A) (sides (tag A) d X i)) : f i = 0 := by
    have b := into l (sub i)
    rcases trio (f i) with g|g|g
    · exact g
    · rw [g] at b
      exact (bad (tagOrder (peel (d:=e) b))).elim
    rw [g] at b
    exact (bad (tagOrder b)).elim
  have a := forced 1 (EJ.embedStem _ d)
  have b := forced 2 (EChain.self _)
  exact absurd (inj (a.trans b.symm)) (by decide)

theorem lengthOrder (s : Payload w) (g : ¬ Has D) (c : ¬ Has Z)
    (h : Enters (code w D d X) (code w D e Z)) : d ≤ e := by
  obtain ⟨f,inj,sub⟩ := MixedOrder.frameMatch s.size (EightGreen.noTag (clear g c e)) h
  by_contra bad
  have forced (i) (l : D.nodes.length+e < (sides D d X i).nodes.length) : f i = 0 := by
    have b := EChain.mono (sub i)
    rcases trio (f i) with k|k|k
    · exact k
    · rw [k] at b
      change _ ≤ (pad 1 e D).nodes.length at b
      rw [padLength] at b
      omega
    rw [k] at b
    change _ ≤ D.nodes.length at b
    omega
  have a := forced 0 (by
    change _ < (pad 1 (D.nodes.length+d) X).nodes.length
    rw [padLength]; omega)
  have b := forced 1 (by
    change _ < (pad 1 d D).nodes.length
    rw [padLength]; omega)
  exact absurd (inj (a.trans b.symm)) (by decide)

theorem reflect (s : Payload w) (g : ¬ Has D) (c : ¬ Has Z)
    (h : Enters (code w D d X) (code w D d Z)) : Enters X Z := by
  obtain ⟨f,_,sub⟩ := MixedOrder.frameMatch s.size (EightGreen.noTag (clear g c d)) h
  have a := sub 0
  have pos := List.length_pos_of_mem X.root
  rcases trio (f 0) with k|k|k
  · rw [k] at a
    exact padOrder (D.nodes.length+d) a
  · rw [k] at a
    have b := EChain.mono a
    change (pad 1 (D.nodes.length+d) X).nodes.length ≤ (pad 1 d D).nodes.length at b
    rw [padLength,padLength] at b
    omega
  rw [k] at a
  have b := EChain.mono a
  change (pad 1 (D.nodes.length+d) X).nodes.length ≤ D.nodes.length at b
  rw [padLength] at b
  omega

#print axioms markerOrder
#print axioms lengthOrder
#print axioms reflect
end TreeThree.NestedRun
