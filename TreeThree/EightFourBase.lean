import TreeThree.EightReplay
import TreeThree.EightValid

/-! A four-vertex allowance suffices to protect a single arbitrary
arm from the marked trees with several side arms. -/
namespace TreeThree.EightFour
open NativeBranches FundingShapes
open EJ (Has into hasRoot rootChild)
open Shift (Clean Payload)
open EChain (tag)
open T5 (frame arms pair)
open Eight (tooBig divePair)
open ShiftReplay (Moves)
open Small (E)
open Mixed (low)
variable {p Y : Small.Bi} {w z X A H D : Bi}

def wrap (X : Bi) := pair (tag 2) X
def two (z H : Bi) := frame z (arms H (fun _ : Fin 1 => leaf C))

theorem pairSize (x y : Bi) : (pair x y).nodes.length = 1+x.nodes.length+y.nodes.length := by
  rw [pair,frame,GoucherSize.sizeGraft]
  simp only [List.finRange,List.map_ofFn,List.ofFn_succ,T5.main,T5.slot,
    Function.comp_def,List.sum_cons,List.ofFn_zero,List.sum_nil,List.map_cons,List.map_nil]
  omega

theorem wrapSize (X : Bi) : (wrap X).nodes.length = X.nodes.length + 4 := by
  rw [wrap,pairSize,show (tag 2).nodes.length = 3 from rfl]
  omega

theorem tagIn (X : Bi) : Enters (tag 2) (wrap X) := T5Wide.pairMark _ _

theorem wrapClean (c : Clean X) : Clean (wrap X) := by
  have h := DModel.limitedTag (Nat.le_refl 2)
  exact ⟨SevenCode.goodPair ⟨h.1,h.2.1,h.2.2.1⟩ c.1,
    SevenCode.goodPair ⟨h.1,h.2.1,h.2.2.2⟩ c.2⟩

theorem wrapBlue (X : Bi) : Has (wrap X) := into (hasRoot _) (tagIn X)

theorem wrapOrder (e : Enters (wrap A) (wrap D)) : Enters A D := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · obtain ⟨g,_,h⟩ := MixedOrder.cancel (z:=tag 2)
      (xs:=fun _ : Fin 1 => A) (ys:=fun _ : Fin 1 => D) ⟨f,fun {_ _} => inj _ _,sub⟩
    exact h 0
  rcases EJPrelude.twoCases i with rfl|rfl
  · have lim : (wrap A).nodes.length ≤ 3 := EChain.mono dive
    rw [wrapSize] at lim
    omega
  exact into (rootChild (a:=arms (tag 2) (fun _ : Fin 1 => A)) 1) dive

theorem twoSize (sz : z.nodes.length = 4) (X : Bi) : (two z X).nodes.length = X.nodes.length + 6 := by
  rw [two,T5.frameSize sz]
  simp only [List.finRange,List.map_ofFn,List.ofFn_succ,T5.main,T5.slot,
    Function.comp_def,List.sum_cons,List.ofFn_zero,List.sum_nil,List.map_cons,List.map_nil,show (leaf C).nodes.length=1 from rfl]
  omega

theorem pairStem (z X : Bi) : Enters (unary C z) (pair z X) :=
  SevenArms.rise (xs:=arms z (fun _ : Fin 1 => X)) (i:=0) (EChain.self _)

theorem twoStem (z H : Bi) : Enters (unary C z) (two z H) :=
  SevenArms.rise (xs:=arms z (arms H (fun _ : Fin 1 => leaf C))) (i:=0) (EChain.self _)

theorem pairMono (z : Bi) (e : Enters A D) : Enters (pair z A) (pair z D) :=
  MixedOrder.frameEnter ⟨id,Function.injective_id,fun _ => e⟩ _

theorem twoCompare (r : Payload w) (blue : Has A) (c : Clean H)
    (e : Enters (two (unary B w) A) (two (unary B w) H)) : Enters A H :=
  ShiftOrder.head blue (ys:=fun _ : Fin 1 => leaf C) (fun _ => Eight.green)
    (ShiftOrder.single r (c.avoid r) (fun _ => Eight.green) e)

theorem pairToTwo (r : Payload w) (blue : Has A) (c : Clean H)
    (e : Enters (pair (unary B w) A) (two (unary B w) H)) : Enters A H := by
  obtain ⟨f,_,sub⟩ := ShiftOrder.single r (c.avoid r) (ys:=fun _ : Fin 1 => leaf C)
    (fun _ => Eight.green) e
  have a := sub 0
  rcases EJPrelude.twoCases (f 0) with eq|eq <;> rw [eq] at a
  · exact a
  exact (Eight.green (into blue a)).elim

theorem noPair (sz : z.nodes.length = 4) (lim : Enters z X → Enters X z) :
    ¬ Enters (two z H) (pair z X) := by
  intro e
  obtain ⟨i,d⟩ := forcedDive _ _ _ _ (by decide : 2 < 3) e
  have out : ¬ Enters (two z H) z := MixedOrder.larger sz _
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact out d
  exact out (into d (lim (into (MixedOrder.main _) d)))

theorem pairValid (r : Shift.Order p Y w) (b : Has X) (c : Clean X) :
    Moves p Y w (real (pair (unary B w) X)) := by
  have h := Eight.blue r X (fun _ : Fin 0 => leaf C) (fun _ => Eight.green) b c
  have eq : arms X (fun _ : Fin 0 => leaf C) = (fun _ : Fin 1 => X) := by
    funext i
    rw [show i = 0 by omega]
    rfl
  rwa [eq] at h

theorem lowClean (c : Clean A) : Clean (low A) := by
  have h (i : Fin 4) : Clean (DiagonalNext.arms (leaf B) 3 A i) := by
    rw [DiagonalNext.arms]
    split
    · exact c
    exact Eight.cleanB
  exact ⟨T5.Good.node (fun i => (h i).1),T5.Good.node (fun i => (h i).2)⟩

theorem lowValid (r : Shift.Order p Y w) (c : Clean A) (b : Has A) :
    Moves p Y w (real (low A)) := by
  have t := ShiftGood.unitLow r (lowClean c) (into b (MixedLow.insert _))
  have e := (NativeBranches.exact ..).mp (SevenArms.up (low A))
  have mark := into b (MixedLow.insert A)
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp mark
  have hit : Small.hit (real (low A)) :=
    fun no => absurd ((f.label (0 : Fin 1)).symm.trans (no _)) (by decide)
  obtain ⟨⟨⟨⟨⟨_,a,d⟩,g⟩,l⟩,j⟩,k⟩ := t
  exact ⟨⟨⟨⟨⟨hit,fun m => a (ProfileTrees.law.trans m e),fun m => d (ProfileTrees.law.trans m e)⟩,
    fun m => g (ProfileTrees.law.trans m e)⟩,fun m => l (ProfileTrees.law.trans m e)⟩,
    fun m => j (ProfileTrees.law.trans m e)⟩,fun m => k (ProfileTrees.law.trans m e)⟩

#print axioms wrapOrder
#print axioms twoCompare
#print axioms noPair
#print axioms lowValid
end TreeThree.EightFour
