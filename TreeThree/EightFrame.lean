import TreeThree.EightSlot

/-! Replace a four-vertex tag by a three-vertex marker and encode
one distinguished side arm. All remaining arms are pure green. -/
namespace TreeThree.Eight
open NativeBranches FundingShapes
open EJ (Has into)
open T5 (frame arms)
open MixedOrder (Fits frameEnter)

structure Frame (z K : Bi) where
  n : Nat
  xs : Fin n → Bi
  pure : ∀ i, ¬ Has (xs i)
  side : Slot z K

namespace Frame
variable {z K w : Bi}

def orig (f : Frame z K) : Bi :=
  match f.side with
  | .empty => frame z f.xs
  | .normal m _ _ _ => frame z (arms m f.xs)
  | .extra => frame z (arms z f.xs)

noncomputable def pack (f : Frame z K) := frame K (arms f.side.code f.xs)

theorem hasK (f : Frame z K) : Enters K f.pack := MixedOrder.main _

theorem contains (f : Frame z K) : Enters (unary C K) f.pack :=
  SevenArms.rise (xs:=arms K (arms f.side.code f.xs)) (i:=0) (EChain.self _)

private def weight {n : Nat} (xs : Fin n → Bi) :=
  ((List.finRange n).map (fun i => (xs i).nodes.length)).sum

private theorem weightArm {n : Nat} (A : Bi) (xs : Fin n → Bi) :
    weight (arms A xs) = A.nodes.length + weight xs := by
  simp only [weight,List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,T5.main,T5.slot,Function.comp_def,List.sum_cons]

private theorem origSize (f : Frame z K) :
    f.orig.nodes.length = 1 + (z.nodes.length + (f.side.cost + weight f.xs)) := by
  unfold orig
  cases h : f.side with
  | empty => rw [frame,GoucherSize.sizeGraft,←weight,weightArm,Slot.cost,Nat.zero_add]
  | normal | extra =>
    dsimp only
    rw [frame,GoucherSize.sizeGraft,←weight,weightArm,weightArm,Slot.cost]

private theorem packSize (f : Frame z K) :
    f.pack.nodes.length = 1 + (K.nodes.length + (f.side.code.nodes.length + weight f.xs)) := by
  rw [pack,frame,GoucherSize.sizeGraft,←weight,weightArm,weightArm]

theorem large (sz : K.nodes.length = 3) (f : Frame z K) : 5 ≤ f.pack.nodes.length := by
  have : 0 < f.side.code.nodes.length := List.length_pos_of_mem f.side.code.root
  rw [packSize,sz]
  omega

private theorem zeroWeight {n : Nat} (xs : Fin n → Bi) (h : weight xs = 0) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have pos : 0 < (xs 0).nodes.length := List.length_pos_of_mem (xs 0).root
    simp only [weight,List.finRange,List.map_ofFn] at h
    simp only [List.ofFn_succ,List.sum_cons,Function.comp_def] at h
    omega

private theorem emptyForest {f g : Frame z K} (h : f.side = .empty) (m : f.n = 0) :
    Enters f.orig g.orig := by
  have no (i : Fin f.n) : False := Nat.not_lt_zero i.val (m ▸ i.isLt)
  have yes {n} (ys : Fin n → Bi) : Fits f.xs ys :=
    ⟨fun i => (no i).elim,fun {i} => (no i).elim,fun i => (no i).elim⟩
  rw [orig,h,orig]
  cases g.side <;> exact frameEnter (yes _) _

theorem blue (f : Frame z K) : Has f.pack :=
  into f.side.blue (EJ.rootChild (a:=arms K (arms f.side.code f.xs)) (Fin.succ 0))

theorem size (sz : K.nodes.length = 3) (zt : (unary B w).nodes.length = 4)
    (f : Frame (unary B w) K) : f.pack.nodes.length ≤ f.orig.nodes.length + 1 := by
  have := Slot.fee sz zt f.side
  rw [packSize,origSize,sz,zt]
  omega

theorem avoid (sz : K.nodes.length = 3) (zt : (unary B w).nodes.length = 4)
    (f : Frame (unary B w) K) : ¬ Enters (unary B w) f.pack := by
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,dive⟩
  · contradiction
  cases i using Fin.cases with
  | zero =>
    have le : (unary B w).nodes.length ≤ K.nodes.length := EChain.mono dive
    omega
  | succ j =>
    cases j using Fin.cases with
    | zero => exact Slot.free sz zt f.side dive
    | succ j => exact f.pure j (into (EJ.hasRoot _) dive)

variable {f g : Frame (unary B w) K}

/-- After the common marker is cancelled, the blue arm can land only
in the other blue arm. The remaining arms keep their original matching. -/
theorem root (sz : K.nodes.length = 3)
    (h : Fits (arms f.side.code f.xs) (arms g.side.code g.xs)) :
    Enters f.orig g.orig := by
  have rel := Slot.reflect sz (ShiftOrder.head f.side.blue g.pure h)
  have plain : Fits f.xs g.xs := MixedOrder.cancel
    (ShiftOrder.changeSide f.side.blue g.pure h (EChain.self K))
  have yes {X Y : Bi} (e : Enters X Y) :
      Enters (frame (unary B w) (arms X f.xs)) (frame (unary B w) (arms Y g.xs)) :=
    frameEnter (ShiftOrder.changeSide f.side.blue g.pure h e) _
  rw [orig,orig]
  revert rel
  cases f.side <;> cases g.side <;> simp only [Slot.Rel] <;> intro rel
  · exact frameEnter plain _
  · exact frameEnter (ShiftOrder.skip plain _) _
  · exact frameEnter (ShiftOrder.skip plain _) _
  · contradiction
  · exact yes rel
  · exact yes rel
  · contradiction
  · contradiction
  exact yes (EChain.self _)

/-- A landing inside a distinguished arm can only occur for a
five-vertex source with no original side arms. -/
theorem descent (sz : K.nodes.length = 3) (i : Fin (g.n+1+1))
    (e : Enters f.pack (arms K (arms g.side.code g.xs) i)) : Enters f.orig g.orig := by
  cases i using Fin.cases with
  | zero =>
    have le : f.pack.nodes.length ≤ K.nodes.length := EChain.mono e
    have := large sz f
    omega
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      have cmp : Enters f.pack g.side.code := e
      have bound := (Slot.limit sz g.side).resolve_right (fun no => no (into f.contains cmp))
      have small := (EChain.mono cmp).trans bound
      rw [packSize,sz] at small
      obtain ⟨positive,empty⟩ := Slot.min sz f.side
      exact emptyForest (empty (by omega)) (zeroWeight f.xs (by omega))
    | succ j => exact (g.pure j (into f.blue e)).elim

theorem reflect (sz : K.nodes.length = 3) (e : Enters f.pack g.pack) :
    Enters f.orig g.orig := by
  rcases (constructorLaw ..).mp e with ⟨_,a,inj,sub⟩|⟨i,dive⟩
  · exact root sz (MixedOrder.cancel (z:=K) ⟨a,fun {_ _} => inj _ _,sub⟩)
  exact descent sz i dive

#print axioms size
#print axioms avoid
#print axioms hasK
#print axioms large
#print axioms root
#print axioms descent
#print axioms reflect
end Frame
end TreeThree.Eight
