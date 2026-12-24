import TreeThree.WidthBoostPlay

/-! At width three we can repeat a pair of identical green sides of
decreasing length. At width two we decrease one fixed side, padding the
variable side to keep the minimum arm length high enough for separation. -/
namespace TreeThree.WidthBoost
open TreeResearch GlobalExchange
open NativeBranches FundingShapes
open EJ (Has)
open T5 (frame arms)
open T5Wide (Open)
open Shift (Payload Clean)
open Band (Play)
open GoucherRuns (weak)
open MultiOrder (Only mono monoOrder)
open MarkerGrowth (iterate)

variable {p Y : Small.Bi} {w X U V : Bi} {k d i j n m t x : Nat}

def line (d : Nat) := stem C d (leaf C)

def pad (k d : Nat) (X : Bi) := if k = 1 then stem C d X else X

def Stage (p Y : Small.Bi) (w : Bi) (k d : Nat) :=
  Shape p Y w (line d) k (pad k d)

def Series (p Y : Small.Bi) (w : Bi) (k d : Nat) (T : Bi) :=
  ∃ i, i < d ∧ Stage p Y w k i T

theorem clearLine (d : Nat) : ¬ Has (line d) :=
  EChain.blue_not_stem _ d

theorem lineLength (d : Nat) : (line d).nodes.length = d+1 := EChain.stemSize _

theorem padLength (d : Nat) (X : Bi) :
    (pad 1 d X).nodes.length = X.nodes.length + d := by
  simp only [pad,if_true]
  induction d with
  | zero => rfl
  | succ d ih => rw [FundingShapes.stem,T5.unarySize,ih,Nat.add_assoc]

theorem padOrder (d : Nat) (e : Enters (pad 1 d U) (pad 1 d V)) : Enters U V := by
  simp only [pad,if_true] at e
  induction d with
  | zero => exact e
  | succ d ih => exact ih (GreensOrder.cancelUnary e)

theorem padClean (d : Nat) (h : Clean X) : Clean (pad 1 d X) := by
  simp only [pad,if_true]
  induction d with
  | zero => exact h
  | succ d ih => exact ShiftGood.unitClean ih

private theorem disjoint (s : Payload w) (mode : k = 1 ∨ k = 2)
    (lt : j < i) (u : Stage p Y w k i U) (v : Stage p Y w k j V) : ¬ Enters U V := by
  obtain ⟨_,_,X,rfl⟩ := u
  obtain ⟨_,⟨ys,no,eq⟩,Z,rfl⟩ := v
  let zs := arms (pad k j Z) (fun _ : Fin k => line j)
  have clear : ∀ a, ¬ Enters (unary B w) (zs a) := by
    intro a h
    have sub : Enters (frame (unary B w) zs) (frame (unary B w) ys) := eq ▸ EChain.self _
    obtain ⟨g,_,hit⟩ := MixedOrder.frameMatch s.size no sub
    exact no (g a) (EJ.into h (hit a))
  intro e
  obtain ⟨f,inj,sub⟩ := MixedOrder.frameMatch s.size clear e
  have forced (a : Fin (k+1))
      (larger : j+1 < (arms (pad k i X) (fun _ : Fin k => line i) a).nodes.length) :
      f a = 0 := by
    have cmp := sub a
    cases h : f a using Fin.cases with
    | zero => rfl
    | succ l =>
      rw [h] at cmp
      have b := EChain.mono cmp
      change _ ≤ (line j).nodes.length at b
      rw [lineLength] at b
      omega
  have every (a : Fin k) : f a.succ = 0 :=
    forced a.succ (by rw [T5.slot,lineLength]; omega)
  rcases mode with rfl|rfl
  · have zero : f 0 = 0 := forced 0 (by
      rw [T5.main,padLength]
      have : 0 < X.nodes.length := List.length_pos_of_mem X.root
      omega)
    exact (Fin.succ_ne_zero (0 : Fin 1)) (inj ((every 0).trans zero.symm))
  exact absurd (inj ((every 0).trans (every 1).symm)) (by decide)

theorem prepend (s : Payload w) (mode : k = 1 ∨ k = 2) (a : Play (Stage p Y w k d) t n)
    (b : Play (Series p Y w k d) (t+n) m) : Play (Series p Y w k (d+1)) t (n+m) := by
  refine Guard.joinPlay a b (fun h => ⟨d,by omega,h⟩) ?_ ?_
  · rintro U ⟨i,le,h⟩
    exact ⟨i,by omega,h⟩
  rintro U V h ⟨i,lt,g⟩
  exact disjoint s mode lt h g

theorem below (s : Payload w) (a : Play (Wide p Y w (k+2)) t n)
    (b : Play (Series p Y w k d) (t+n) m) : Play (Wide p Y w (k+1)) t (n+m) := by
  refine Guard.joinPlay a b ?_ ?_ ?_
  · rintro X ⟨h,l,le,wid⟩
    exact ⟨h,l,by omega,wid⟩
  · rintro U ⟨_,_,h⟩
    exact ⟨h.1,k+1,Nat.le_refl _,h.2.1⟩
  rintro X U ⟨_,l,le,wid⟩ ⟨_,_,h⟩ e
  have := widthOrder s wid h.2.1 e
  omega

theorem rowTwo (r : Shift.Order p Y w) (h : n ≤ peak x Open) (fit : x+6+2*d ≤ t) :
    Play (Stage p Y w 1 d) t n :=
  openPlay r (a:=d) (clearLine d) (by decide) (fun X => (padLength d X).le)
    (padOrder d) (padClean d) h (by rw [lineLength]; omega)

theorem rowThree (r : Shift.Order p Y w) (fit : x+8+2*d ≤ t) :
    Play (Stage p Y w 2 d) t (weak x) := by
  obtain ⟨ts,leg,_,sz⟩ := (peakSpec (x+1) (fun _ : TreeResearch.Tree 1 => True)).1
  let us := ts.map (mono (1 : Fin 2))
  have play : TreeLegal (x+1) us :=
    transfer (mono 1) (fun e => (monoOrder _ _ _).mp e) (fun _ => Nat.le_refl _) leg
  have count : us.length = weak x := (List.length_map ..).trans sz
  refine framePlay r (f:=id) (a:=0) (k:=2) (clearLine d) (fun _ => Nat.le_refl _)
    (fun e => e) play ?_ (by rw [lineLength]; omega) count.ge
  intro T m
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp m
  have g : Only 1 (mono (1 : Fin 2) U) := fun _ => rfl
  exact ⟨clean (.inr g),.inr (WidePure.only g)⟩

theorem triples (r : Shift.Order p Y w) (fit : x+8+2*d ≤ t) :
    Play (Series p Y w 2 (d+1)) t (iterate weak (d+1) x) := by
  induction d generalizing x t with
  | zero =>
    exact (rowThree r fit).weaken (fun h => ⟨0,by decide,h⟩) (Nat.le_refl _)
  | succ d ih =>
    have a := rowThree r fit
    have b := ih (t:=t+weak x) (x:=weak x) (by omega)
    exact (prepend r.payload (.inr rfl) a b).weaken (fun h => h) (Nat.le_add_left _ _)

noncomputable def height := (4+weak 3)/2
noncomputable def length := iterate weak (height+1) 0
noncomputable def steps := length/8

theorem prior : PureFinal.width ≤ length := by
  have enough : 8 ≤ iterate weak height 0 := by
    have big : 8 ≤ iterate weak 4 0 := by
      rw [SafeGrowth.last]
      have a := GoucherRuns.iterGrow weak GoucherRuns.weakGrow 3 0
      exact ((by decide : 8 ≤ 9).trans nine).trans
        (FundingTail.peakMono _ (Nat.add_le_add_right (by omega) _))
    have lo : 4 ≤ height := by have := nine; unfold height; omega
    exact big.trans (SafeGrowth.iterSteps GoucherRuns.weakGrow lo)
  rw [length,SafeGrowth.last]
  exact FundingTail.peakMono _ (Nat.add_le_add_right enough 1)

theorem great : GoucherRuns.weak 8 / 8 ≤ steps :=
  Nat.div_le_div_right prior

theorem tripleStart (r : Shift.Order p Y w) :
    Play (Wide p Y w 3) 10 (2+weak 3+length) := by
  have cap : 0+8+2*height ≤ 10+(2+weak 3) := by unfold height; omega
  exact below r.payload (wideFour r) (triples r cap)

#print axioms rowTwo
#print axioms triples
#print axioms great
#print axioms tripleStart
end TreeThree.WidthBoost
