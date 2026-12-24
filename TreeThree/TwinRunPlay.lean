import TreeThree.WidthBoostRows

/-! Replace the two identical fixed paths in a triple by two copies
of each successive member of a one-colour play. An embedding across
blocks would have to compare two different members of that play. -/
namespace TreeThree.TwinRun
open TreeResearch GlobalExchange
open NativeBranches (Enters real)
open NativeAddresses (present isomorphism)
open FundingShapes (Bi B C unary)
open EJ (Has)
open T5 (frame arms)
open Shift (Payload)
open Band (Play)
open GoucherRuns (weak weakGrow)
open MultiOrder (Only mono monoOrder)
open MarkerGrowth (iterate)
open WidthBoost (Shape Wide Width)

variable {p Y : Small.Bi} {w D E U V : Bi} {t k x : Nat} {A F : Tree 1}

noncomputable def marker (A : Tree 1) := present (mono (1 : Fin 2) A)

theorem size (A : Tree 1) : (marker A).nodes.length = A.n := NativeAddresses.size _

theorem green (A : Tree 1) : ¬ Has (marker A) :=
  WidePure.only (T:=mono (1 : Fin 2) A) (fun _ => rfl)

theorem reflect (h : Enters (marker A) (marker F)) : Nonempty (Embedding A F) := by
  obtain ⟨f,_,_⟩ := isomorphism (mono (1 : Fin 2) A)
  obtain ⟨_,g,_⟩ := isomorphism (mono (1 : Fin 2) F)
  obtain ⟨l⟩ := (NativeBranches.exact ..).mp h
  exact (monoOrder (1 : Fin 2) _ _).mp ⟨g.comp (l.comp f)⟩

def Rows (p Y : Small.Bi) (w : Bi) (xs : List (Tree 1)) (U : Bi) :=
  ∃ A ∈ xs, Shape p Y w (marker A) 2 id U

/-- A match sends at least one of the two copies of D to a copy of E.
The free side can take at most one arm. -/
theorem compare (s : Payload w)
    (u : Shape p Y w D 2 id U) (v : Shape p Y w E 2 id V) (e : Enters U V) :
    Enters D E := by
  obtain ⟨_,_,X,rfl⟩ := u
  obtain ⟨_,⟨ys,no,eq⟩,Z,rfl⟩ := v
  let zs := arms Z (fun _ : Fin 2 => E)
  have clear : ∀ i, ¬ Enters (unary B w) (zs i) := by
    intro i h
    have sub : Enters (frame (unary B w) zs) (frame (unary B w) ys) := eq ▸ EChain.self _
    obtain ⟨g,_,hit⟩ := MixedOrder.frameMatch s.size no sub
    exact no (g i) (EJ.into h (hit i))
  obtain ⟨f,inj,sub⟩ := MixedOrder.frameMatch s.size clear e
  by_contra bad
  have each (i : Fin 2) : f i.succ = 0 := by
    have h := sub i.succ
    cases a : f i.succ using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [a] at h
      exact (bad h).elim
  exact absurd (inj ((each 0).trans (each 1).symm)) (by decide)

/-- The variable side carries a full one-colour game. -/
theorem block (r : Shift.Order p Y w) (h : ¬ Has D)
    (fit : x+6+2*D.nodes.length ≤ t) : Play (Shape p Y w D 2 id) t (weak x) := by
  obtain ⟨ts,leg,_,sz⟩ := (peakSpec (x+1) (fun _ : Tree 1 => True)).1
  let us := ts.map (mono (1 : Fin 2))
  have play : TreeLegal (x+1) us :=
    transfer (mono 1) (fun e => (monoOrder _ _ _).mp e) (fun _ => Nat.le_refl _) leg
  have len : us.length = weak x := (List.length_map ..).trans sz
  refine WidthBoost.framePlay r (f:=id) (a:=0) (k:=2) h (fun _ => Nat.le_refl _)
    (fun e => e) play ?_ (by omega) len.ge
  intro T m
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp m
  have g : Only 1 (mono (1 : Fin 2) U) := fun _ => rfl
  exact ⟨WidthBoost.clean (.inr g),.inr (green U)⟩

/-- After a block of length weak x, the next marker allowance increases
by one. Its two copies consume two of the x previously reserved vertices. -/
theorem replay (r : Shift.Order p Y w) {xs : List (Tree 1)} (ok : TreeLegal k xs)
    (pos : 0 < xs.length) (large : 2 ≤ x) (fit : x+6+2*k ≤ t) :
    Play (Rows p Y w xs) t (iterate weak xs.length x) := by
  induction xs generalizing t k x with
  | nil => contradiction
  | cons A xs ih =>
    have fee : x+6+2*(marker A).nodes.length ≤ t := by
      rw [size]
      have m : A.n ≤ k := ok.1
      omega
    have first := block r (green A) fee
    have here {U} (u : Shape p Y w (marker A) 2 id U) : Rows p Y w (A::xs) U :=
      ⟨A,.head _,u⟩
    by_cases h : xs = []
    · subst xs
      exact first.weaken here (Nat.le_refl _)
    have count : 0 < xs.length := List.length_pos_iff.mpr h
    have rest := ih (t:=t+weak x) (x:=weak x) ok.2.2 count
      (large.trans (weakGrow x).le) (by omega)
    have full : Play (Rows p Y w (A::xs)) t (weak x + iterate weak xs.length (weak x)) := by
      refine Guard.joinPlay first rest here ?_ ?_
      · rintro U ⟨F,m,e⟩
        exact ⟨F,.tail _ m,e⟩
      rintro U V u ⟨F,m,v⟩ e
      exact ok.2.1 _ m (reflect (compare r.payload u v e))
    exact full.weaken (fun g => g) (Nat.le_add_left _ _)

theorem afterFour (r : Shift.Order p Y w) {xs : List (Tree 1)} {n m : Nat}
    (front : Play (Wide p Y w 4) t n) (rest : Play (Rows p Y w xs) (t+n) m) :
    Play (Wide p Y w 3) t (n+m) := by
  refine Guard.joinPlay front rest ?_ ?_ ?_
  · rintro X ⟨h,l,le,wid⟩
    exact ⟨h,l,by omega,wid⟩
  · rintro X ⟨_,_,h,wid,_⟩
    exact ⟨h,3,le_rfl,wid⟩
  rintro X U ⟨_,l,le,wid⟩ ⟨_,_,_,v,_⟩ e
  have := WidthBoost.widthOrder r.payload wid v e
  omega

#print axioms compare
#print axioms replay
end TreeThree.TwinRun
