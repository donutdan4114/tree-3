import TreeThree.ElevenBase

/-! Encode a remaining forest by a triple. M is a marker containing
each of the first triple's sides. At most two remaining sides can
contain M. Set aside two sides covering all such exceptions. Every
other side is stored with M under a common green root. -/
namespace TreeThree.Eleven
open TreeResearch NativeBranches FundingShapes EJ
open Small (E)
open Shift (Payload)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter frameMatch main)
open MarkedNext (Wide SameTree)

variable {p Y T U : Small.Bi} {w M X A D V : Bi} {t n m : Nat}
  {us : Fin n → Bi} {vs : Fin m → Bi}


namespace Pack

structure Row (M : Bi) where
  n : Nat
  x : Bi
  y : Bi
  xs : Fin n → Bi
  first : ¬Has x
  second : ¬Has y
  clear : ∀ i, ¬Has (xs i)
  free : ∀ i, ¬Enters M (xs i)

def Row.old (w : Bi) (f : Row M) := frame (unary B w) (arms f.x (arms f.y f.xs))
def slot (M X : Bi) := unary C (pair M X)
def Row.side (f : Row M) := arms (frame M f.xs) (EightCover.two (slot M f.x) (slot M f.y))
def Row.out (w : Bi) (f : Row M) := frame (unary B w) f.side

theorem noBlue (a : ¬Has M) (c : ∀ i, ¬Has (us i)) : ¬Has (frame M us) := by
  intro h
  obtain ⟨j,b⟩ := hasNode.mp h
  cases j using Fin.cases with
  | zero => exact a b
  | succ j => exact c j b

theorem slotClear (a : ¬Has M) (c : ¬Has X) : ¬Has (slot M X) := by
  intro h
  obtain ⟨_,b⟩ := hasNode.mp h
  exact noBlue a (us:=fun _ : Fin 1 => X) (fun _ => c) b

theorem Row.green (a : ¬Has M) (f : Row M) (i) : ¬Has (f.side i) := by
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact noBlue a f.clear
  · exact slotClear a f.first
  exact slotClear a f.second

theorem slotSize (M X : Bi) :
    (slot M X).nodes.length = M.nodes.length + X.nodes.length + 2 := by
  rw [slot,T5.unarySize,EightFour.pairSize]
  omega

theorem frameSize (M : Bi) (us : Fin n → Bi) :
    (frame M us).nodes.length =
      1 + (M.nodes.length + ((List.finRange n).map (fun i => (us i).nodes.length)).sum) := by
  rw [frame,GoucherSize.sizeGraft]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,T5.main,T5.slot,Function.comp_def,List.sum_cons]

theorem Row.size (s : Payload w) (f : Row M) :
    (f.out w).nodes.length = (f.old w).nodes.length + (3*M.nodes.length+5) := by
  rw [out,old,T5.frameSize s.size,T5.frameSize s.size]
  simp only [List.finRange,List.map_ofFn]
  simp only [side,EightCover.two,List.ofFn_succ,List.ofFn_zero,T5.main,T5.slot,
    Function.comp_def,List.sum_cons,List.sum_nil,slotSize,frameSize]
  simp only [List.finRange,List.map_ofFn,Function.comp_def]
  omega

theorem slotTag (M X : Bi) : Enters (Twin.tag M) (slot M X) := by
  have first : Enters (unary C M) (pair M X) :=
    SevenArms.rise (xs:=arms M (fun _ : Fin 1 => X)) (i:=0) (EChain.self _)
  exact SevenArms.rise (xs:=fun _ : Fin 1 => pair M X) (i:=0) first

theorem noTag (free : ∀ i, ¬ Enters M (us i)) : ¬Enters (Twin.tag M) (frame M us) := by
  intro h
  obtain ⟨j,e⟩ := Twin.below h
  cases j using Fin.cases with
  | zero =>
    have le : (unary C M).nodes.length ≤ M.nodes.length := EChain.mono e
    rw [T5.unarySize] at le
    omega
  | succ j => exact free j (into (SevenArms.up _) e)

theorem slotOrder (e : Enters (slot M X) (slot M D)) : Enters X D := by
  have h : Enters (pair M X) (pair M D) := GreensOrder.cancelUnary e
  rcases (constructorLaw ..).mp h with ⟨_,f,inj,sub⟩|⟨j,d⟩
  · obtain ⟨_,_,cmp⟩ := MixedOrder.cancel (z:=M) (xs:=fun _ : Fin 1 => X)
      (ys:=fun _ : Fin 1 => D) ⟨f,fun {_ _} => inj _ _,sub⟩
    exact cmp 0
  rcases EJPrelude.twoCases j with rfl|rfl
  · exact (Twin.larger _ _ d).elim
  exact into (rootChild (a:=arms M (fun _ : Fin 1 => X)) 1) d

theorem frameOrder (free : ∀ i, ¬ Enters M (vs i))
    (e : Enters (frame M us) (frame M vs)) : Fits us vs := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,d⟩
  · exact MixedOrder.cancel (z:=M) ⟨f,fun {_ _} => inj _ _,sub⟩
  cases i using Fin.cases with
  | zero => exact (Twin.larger _ _ d).elim
  | succ j => exact (free j (into (main _) d)).elim

theorem put (x : Enters X A) (h : Fits us vs) : Fits (arms X us) (arms A vs) := by
  obtain ⟨f,inj,sub⟩ := h
  let g : Fin (n+1) → Fin (m+1) := Fin.cases 0 (fun i => (f i).succ)
  refine ⟨g,?_,?_⟩
  · intro i j e
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact ((f j).succ_ne_zero e.symm).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ((f i).succ_ne_zero e).elim
      | succ j => exact congrArg Fin.succ (inj (Fin.succ_inj.mp e))
  intro i
  cases i using Fin.cases with
  | zero => exact x
  | succ j => exact sub j


theorem putSwap (x : Enters X A) (y : Enters D V) (f : Fits us vs) :
    Fits (arms X (arms D us)) (arms V (arms A vs)) := by
  obtain ⟨g,inj,sub⟩ := put x (put y f)
  let swap := Equiv.swap (0 : Fin (m+2)) 1
  have eq (i : Fin (m+2)) : arms A (arms V vs) i = arms V (arms A vs) (swap i) := by
    cases i using Fin.cases with
    | zero => rw [show swap 0 = 1 from Equiv.swap_apply_left _ _]; rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rw [show swap (Fin.succ 0) = 0 from Equiv.swap_apply_right _ _]; rfl
      | succ i =>
        have u : i.succ.succ ≠ (0 : Fin (m+2)) := Fin.succ_ne_zero _
        have v : i.succ.succ ≠ (1 : Fin (m+2)) := fun h => i.succ_ne_zero (Fin.succ_inj.mp h)
        rw [show swap i.succ.succ = i.succ.succ from Equiv.swap_apply_of_ne_of_ne u v]
        rfl
  refine ⟨swap ∘ g,swap.injective.comp inj,?_⟩
  intro i
  rw [Function.comp_apply,←eq]
  exact sub i

theorem Row.reflect (s : Payload w) (a : ¬Has M) (f g : Row M)
    (e : Enters (f.out w) (g.out w)) : Enters (f.old w) (g.old w) := by
  obtain ⟨u,inj,sub⟩ := frameMatch (xs:=f.side) s.size (EightGreen.noTag (green a g)) e
  have one : u 1 ≠ 0 := by
    intro h
    have b := sub 1
    rw [h] at b
    exact noTag g.free (into (slotTag M f.x) b)
  have two : u 2 ≠ 0 := by
    intro h
    have b := sub 2
    rw [h] at b
    exact noTag g.free (into (slotTag M f.y) b)
  have ne : u 1 ≠ u 2 := fun h => absurd (inj h) (by decide)
  have zero : u 0 = 0 := by
    have x : u 0 ≠ u 1 := fun h => absurd (inj h) (by decide)
    have y : u 0 ≠ u 2 := fun h => absurd (inj h) (by decide)
    omega
  have head := sub 0
  rw [zero] at head
  have tail := frameOrder (us:=f.xs) g.free head
  have x := sub 1
  have y := sub 2
  have split : (u 1=1 ∧ u 2=2) ∨ (u 1=2 ∧ u 2=1) :=
    (by decide : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j →
      (i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) _ _ one two ne
  rcases split with ⟨b,c⟩|⟨b,c⟩ <;>
    rw [b] at x <;> rw [c] at y
  · exact frameEnter (put (slotOrder x) (put (slotOrder y) tail)) _
  exact frameEnter (putSwap (slotOrder x) (slotOrder y) tail) _

#print axioms Row.size
#print axioms Row.reflect
end Pack
end TreeThree.Eleven
