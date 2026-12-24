import TreeThree.NestedRunTag

/-! At each branching marker run x+1 blocks, with d declining from x
to zero. The last of these supplies the budget for the next marker. -/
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


def Block (w D : Bi) (d : Nat) (T : Bi) := ∃ X, ¬ Has X ∧ T = code w D d X

def Stack (w D : Bi) (d : Nat) (T : Bi) := ∃ i, i ≤ d ∧ Block w D i T

def Rows (w : Bi) (xs : List (Tree 1)) (T : Bi) := ∃ A ∈ xs, ∃ d, Block w (tag A) d T

noncomputable def gain (x : Nat) := iterate weak x x

theorem block (s : Payload w) (g : ¬ Has D)
    (fit : x+6+3*D.nodes.length+2*d ≤ t) : Play (Block w D d) t (weak x) := by
  obtain ⟨ts,leg,_,sz⟩ := (peakSpec (x+1) (fun _ : Tree 1 => True)).1
  let f (A : Tree 1) := code w D d (marker A)
  refine ⟨ts.map f,?_,by rw [List.length_map,sz]; exact le_rfl,?_⟩
  · clear sz
    have send {k t : Nat} {xs : List (Tree 1)} (ok : TreeLegal k xs)
        (le : k+5+3*D.nodes.length+2*d ≤ t) : Spine.Run t (xs.map f) := by
      induction xs generalizing k t with
      | nil => trivial
      | cons A xs ih =>
        refine ⟨?_,?_,ih ok.2.2 (by omega)⟩
        · change (code w D d (marker A)).nodes.length ≤ _
          rw [size s,TwinRun.size]
          have h : A.n ≤ k := ok.1
          omega
        intro U m e
        obtain ⟨F,k,rfl⟩ := List.mem_map.mp m
        exact ok.2.1 _ k (TwinRun.reflect (reflect s g (TwinRun.green F) e))
    exact send leg (by omega)
  intro U m
  obtain ⟨F,_,rfl⟩ := List.mem_map.mp m
  exact ⟨marker F,TwinRun.green F,rfl⟩

theorem stack (s : Payload w) (g : ¬ Has D)
    (fit : x+6+3*D.nodes.length+2*d ≤ t) :
    Play (Stack w D d) t (iterate weak (d+1) x) := by
  induction d generalizing x t with
  | zero =>
    exact (block s g fit).weaken (fun h => ⟨0,le_rfl,h⟩) le_rfl
  | succ d ih =>
    have first := block s g fit
    have rest := ih (t:=t+weak x) (x:=weak x) (by omega)
    have full : Play (Stack w D (d+1)) t (weak x + iterate weak (d+1) (weak x)) := by
      refine Guard.joinPlay first rest (fun h => ⟨d+1,le_rfl,h⟩) ?_ ?_
      · rintro T ⟨i,le,h⟩
        exact ⟨i,Nat.le.step le,h⟩
      rintro U V ⟨X,_,rfl⟩ ⟨i,le,Z,c,rfl⟩ e
      have := lengthOrder s g c e
      omega
    exact full.weaken (fun h => h) (Nat.le_add_left _ _)

theorem rising (x : Nat) : x ≤ gain x :=
  (Nat.le_add_right _ x).trans (GoucherRuns.iterGrow weak weakGrow x x)

theorem replay (s : Payload w) {xs : List (Tree 1)} (ok : TreeLegal k xs)
    (pos : 0 < xs.length) (large : 12 ≤ x) (fit : 3*x+12+3*k ≤ t) :
    Play (Rows w xs) t (iterate gain xs.length x) := by
  induction xs generalizing t k x with
  | nil => contradiction
  | cons A xs ih =>
    have fee : x+6+3*(tag A).nodes.length+2*x ≤ t := by
      rw [tagSize]
      have m : A.n ≤ k := ok.1
      omega
    have first := stack s (tagGreen A) fee
    rw [SafeGrowth.last] at first
    change Play (Stack w (tag A) x) t (weak (gain x)) at first
    have here {U} (u : Stack w (tag A) x U) : Rows w (A::xs) U := by
      obtain ⟨i,_,h⟩ := u
      exact ⟨A,.head _,i,h⟩
    by_cases h : xs = []
    · subst xs
      exact first.weaken here (weakGrow (gain x)).le
    have count : 0 < xs.length := List.length_pos_iff.mpr h
    have hi := large.trans (rising x)
    have funds := Spine.four (gain x) (by omega)
    have rest := ih (t:=t+weak (gain x)) (x:=gain x) ok.2.2 count hi (by omega)
    have full : Play (Rows w (A::xs)) t (weak (gain x) + iterate gain xs.length (gain x)) := by
      refine Guard.joinPlay first rest here ?_ ?_
      · rintro U ⟨F,m,v⟩
        exact ⟨F,.tail _ m,v⟩
      rintro U V ⟨d,_,X,_,rfl⟩ ⟨F,m,e,Z,c,rfl⟩ h
      exact ok.2.1 _ m (markerOrder s c h)
    exact full.weaken (fun h => h) (Nat.le_add_left _ _)

noncomputable def count := weak 281474976710640
noncomputable def length := iterate gain count 12
noncomputable def steps := length/8

theorem start (r : Shift.Order p Y w) :
    Play (Wide p Y w 3) 10 (2+weak 3+length) := by
  obtain ⟨ts,leg,_,sz⟩ := (peakSpec (281474976710640+1) (fun _ : Tree 1 => True)).1
  change ts.length = count at sz
  have pos : 0 < ts.length := by rw [sz]; exact Nat.lt_trans (by decide) (weakGrow _)
  have fit : 3*12+12+3*(281474976710640+1) ≤ 10+(2+weak 3) := by
    rw [WeakExact.value]
    decide
  have play := replay r.payload leg pos (by decide : 12 ≤ 12) fit
  rw [sz] at play
  have valid {U} (u : Rows w ts U) : WidthBoost.Allowed p Y w U ∧ Width w 3 U := by
    obtain ⟨A,_,i,X,c,rfl⟩ := u
    exact wide r (tagGreen A) c i
  refine Guard.joinPlay (WidthBoost.wideFour r) play ?_ ?_ ?_
  · rintro X ⟨h,l,le,wid⟩
    exact ⟨h,l,by omega,wid⟩
  · exact fun u => ⟨(valid u).1,3,le_rfl,(valid u).2⟩
  rintro X U ⟨_,l,le,wid⟩ h e
  have := WidthBoost.widthOrder r.payload wid (valid h).2 e
  omega

#print axioms replay
#print axioms start
end TreeThree.NestedRun
