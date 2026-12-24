import TreeThree.TwinFinal
import TreeThree.PureFinal
import TreeThree.GuardPlay

/-! A marked block consists of a distinguished tag, a variable side, and
a prescribed number of copies of one fixed pure side. The tag cancels,
and a permutation of the other sides still compares the variable sides. -/
namespace TreeThree.WidthBoost
open TreeResearch GlobalExchange
open NativeBranches FundingShapes
open EJ (Has into)
open NativeAddresses (present isomorphism)
open T5 (frame arms)
open T5Wide (Open)
open Shift (Payload Clean)
open Band (Play)
open GoucherRuns (weak)
open MultiOrder (Only mono monoOrder)

variable {p Y S T : Small.Bi} {w A D X U V : Bi} {k m n t a : Nat}

def frameAt (w D : Bi) (k : Nat) (X : Bi) :=
  frame (unary B w) (arms X (fun _ : Fin k => D))

theorem frameCost (s : Payload w) (D X : Bi) (k : Nat) :
    (frameAt w D k X).nodes.length = X.nodes.length + (5 + k*D.nodes.length) := by
  rw [frameAt,T5.frameSize s.size]
  simp only [List.finRange,List.map_ofFn,List.ofFn_succ,Function.comp_def,T5.main,T5.slot,
    List.map_cons,List.sum_cons]
  have sum (m : Nat) : (List.ofFn (fun _ : Fin m => D.nodes.length)).sum = m*D.nodes.length := by
    induction m with
    | zero => simp
    | succ m ih => rw [List.ofFn_succ,List.sum_cons,Nat.succ_mul,Nat.add_comm _ D.nodes.length]; exact congrArg _ ih
  rw [sum]
  omega

theorem frameOrder (s : Payload w) (green : ¬ Has D) (c : Clean V)
    (e : Enters (frameAt w D k U) (frameAt w D k V)) : Enters U V := by
  obtain ⟨f,inj,sub⟩ := MixedOrder.frameMatch s.size
    (NineQuad.sideFree s (xs:=fun _ : Fin k => D) (fun _ => green) c) e
  obtain ⟨j,eq⟩ := Finite.surjective_of_injective inj 0
  have hit := sub j
  rw [eq] at hit
  cases j using Fin.cases with
  | zero => exact hit
  | succ j =>
    have cmp := sub 0
    cases h : f 0 using Fin.cases with
    | zero => rw [h] at cmp; exact cmp
    | succ l => rw [h] at cmp; exact into cmp hit

theorem clean (ok : Open T) : Clean (present T) := by
  refine ⟨(T5Wide.clean T5.chain ?_ (.inl rfl) (.inr rfl) ok).1,
    (T5Wide.clean T5.stars ?_ (.inr rfl) (.inl rfl) ok).1⟩
  all_goals rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)

def Allowed (p Y : Small.Bi) (w X : Bi) :=
  Outside (NineQuad.Remain p Y w .twin) (TwinRows.Inside w) (real X)

def Width (w : Bi) (k : Nat) (T : Bi) :=
  ∃ xs : Fin k → Bi, (∀ i, ¬ Enters (unary B w) (xs i)) ∧ T = frame (unary B w) xs

def Shape (p Y : Small.Bi) (w D : Bi) (k : Nat) (f : Bi → Bi) (T : Bi) :=
  Allowed p Y w T ∧ Width w (k+1) T ∧ ∃ X, T = frameAt w D k (f X)

def Wide (p Y : Small.Bi) (w : Bi) (m : Nat) (T : Bi) :=
  Allowed p Y w T ∧ ∃ k, m ≤ k ∧ Width w k T

theorem widthOrder (s : Payload w) (x : Width w k X) (u : Width w m U) (e : Enters X U) :
    k ≤ m := by
  obtain ⟨xs,_,rfl⟩ := x
  obtain ⟨ys,no,rfl⟩ := u
  exact (MixedOrder.frameMatch s.size no e).le

theorem tagGood (h : NineQuad.Remain p Y w .twin (real X)) (mark : Enters (unary B w) X) :
    Allowed p Y w X :=
  ⟨h,fun no => no ((NativeBranches.exact ..).mp mark)⟩

theorem frameGood (r : Shift.Order p Y w) (green : ¬ Has D) {f : Bi → Bi}
    (c : Clean (f X)) (few : k ≤ 1 ∨ ¬ Has (f X)) :
    Shape p Y w D k f (frameAt w D k (f X)) := by
  let ds := fun _ : Fin k => D
  have clear : ∀ i, ¬ Has (ds i) := fun _ => green
  have no := NineQuad.sideFree r.payload clear c
  refine ⟨tagGood ?_ (MixedOrder.main _),⟨_,no,rfl⟩,X,rfl⟩
  by_cases has : Has (f X)
  · exact ⟨NineTime.blue r has (.inl c) clear (few.resolve_right (fun h => h has)),
      NineQuad.noTwin r.payload no⟩
  apply NineQuad.pure r (xs:=arms (f X) ds)
  intro i
  cases i using Fin.cases with
  | zero => exact has
  | succ => exact green

theorem framePlay (r : Shift.Order p Y w) {f : Bi → Bi} (green : ¬ Has D)
    (fee : ∀ X, (f X).nodes.length ≤ X.nodes.length+a)
    (reflect : ∀ {U V}, Enters (f U) (f V) → Enters U V)
    {xs : List Small.Bi} (play : TreeLegal t xs)
    (allowed : ∀ T ∈ xs, Clean (f (present T)) ∧ (k ≤ 1 ∨ ¬ Has (f (present T))))
    {b : Nat} (fit : t+a+(5+k*D.nodes.length) ≤ b) (len : n ≤ xs.length) :
    Play (Shape p Y w D k f) b n := by
  let code (T : Small.Bi) := frameAt w D k (f (present T))
  refine ⟨xs.map code,?_,by rwa [List.length_map],?_⟩
  · clear len
    induction xs generalizing t b with
    | nil => trivial
    | cons S xs ih =>
      refine ⟨?_,?_,ih play.2.2 (fun T h => allowed T (.tail _ h)) (by omega)⟩
      · change (frameAt w D k (f (present S))).nodes.length ≤ _
        rw [frameCost r.payload]
        have bound := fee (present S)
        rw [NativeAddresses.size] at bound
        have := play.1
        omega
      intro U m e
      obtain ⟨T,h,rfl⟩ := List.mem_map.mp m
      have sub := reflect (frameOrder r.payload green (allowed T (.tail _ h)).1 e)
      obtain ⟨b,_,_⟩ := isomorphism S
      obtain ⟨_,d,_⟩ := isomorphism T
      obtain ⟨l⟩ := (NativeBranches.exact ..).mp sub
      exact play.2.1 _ h ⟨d.comp (l.comp b)⟩
  intro X m
  obtain ⟨T,h,rfl⟩ := List.mem_map.mp m
  exact frameGood r green (allowed T h).1 (allowed T h).2

theorem greenPlay (r : Shift.Order p Y w) {x : Nat} (le : n ≤ weak x)
    (fit : x+1+(5+k) ≤ t) : Play (Shape p Y w (leaf C) k id) t n := by
  obtain ⟨ts,leg,_,sz⟩ := (peakSpec (x+1) (fun _ : TreeResearch.Tree 1 => True)).1
  let us := ts.map (mono (1 : Fin 2))
  have play : TreeLegal (x+1) us :=
    transfer (mono 1) (fun e => (monoOrder _ _ _).mp e) (fun _ => Nat.le_refl _) leg
  have count : us.length = weak x := (List.length_map ..).trans sz
  refine framePlay r (a:=0) Eight.green (fun _ => Nat.le_refl _) (fun e => e)
    play ?_ (by change x+1+0+(5+k*1) ≤ t; omega) (le.trans count.ge)
  intro T m
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp m
  have g : Only 1 (mono (1 : Fin 2) U) := fun _ => rfl
  exact ⟨clean (.inr g),.inr (WidePure.only g)⟩

theorem openPlay (r : Shift.Order p Y w) {f : Bi → Bi} (green : ¬ Has D)
    (few : k ≤ 1) (fee : ∀ X, (f X).nodes.length ≤ X.nodes.length+a)
    (reflect : ∀ {U V}, Enters (f U) (f V) → Enters U V)
    (safe : ∀ {X}, Clean X → Clean (f X)) {x : Nat} (le : n ≤ peak x Open)
    (fit : x+a+(5+k*D.nodes.length) ≤ t) :
    Play (Shape p Y w D k f) t n := by
  obtain ⟨xs,h,ok,len⟩ := (peakSpec x Open).1
  exact framePlay r green fee reflect h (fun T m => ⟨safe (clean (ok T m)),.inl few⟩)
    fit (le.trans len.ge)

theorem descend (s : Payload w) {f : Bi → Bi} (h : Play (Wide p Y w (k+2)) t n)
    (g : Play (Shape p Y w D k f) (t+n) m) : Play (Wide p Y w (k+1)) t (n+m) := by
  refine Guard.joinPlay h g ?_ ?_ ?_
  · rintro X ⟨a,l,le,wid⟩
    exact ⟨a,l,by omega,wid⟩
  · exact fun b => ⟨b.1,k+1,Nat.le_refl _,b.2.1⟩
  rintro X U ⟨_,l,le,wid⟩ b e
  have := widthOrder s wid b.2.1 e
  omega

#print axioms greenPlay
#print axioms openPlay
#print axioms descend
end TreeThree.WidthBoost
