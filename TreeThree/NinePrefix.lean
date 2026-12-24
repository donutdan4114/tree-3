import TreeThree.NineTime

/-! Twelve moves on turns 9 through 20. We only test the small side
forests by computation. The common four-vertex tag cancels, and any
embedding would send each pair of distinct sides to distinct targets. -/
namespace TreeThree.NinePrefix
open TreeResearch NativeBranches FundingShapes
open T5 (frame arms forkTop)
open EJ (Has into)
open MixedOrder (Fits main frameMatch)
open Shift (Payload)
open Small (hit)

variable {p Y : Small.Bi} {z w T H : Bi}

private inductive Group where
  | first (x : Bi)
  | four
  | triple (x y : Bi)

private def Group.width : Group → Nat
  | .first _ => 2
  | .four => 4
  | .triple _ _ => 3

private def Group.side : (a : Group) → Fin a.width → Bi
  | .first x => EightCover.two (leaf B) x
  | .four => fun _ => leaf C
  | .triple x y => arms x (EightCover.two y (leaf C))

private def groups : List Group :=
  let g := leaf C
  let gg := unary C g
  let chain := unary C gg
  [.first chain,.first forkTop,.four,.triple gg gg,
    .triple (unary C chain) g,.triple (unary C forkTop) g,
    .triple (fork C gg g) g,.triple T5.starTop g,
    .triple forkTop g,.triple chain g,.triple gg g,.triple g g]

def front (z : Bi) := groups.map fun a => frame z a.side

theorem length (z : Bi) : (front z).length = 12 := rfl

private def green (X : Bi) : Bool :=
  !Alphabet.fits (Patterns.realize (leaf B)) (Patterns.realize X)

private theorem clear {X : Bi} (h : green X = true) : ¬ Has X := by
  intro e
  have sub := (NativeBranches.exact ..).mp e
  rw [←Patterns.realize_eq,←Patterns.realize_eq] at sub
  unfold green at h
  rw [Alphabet.fits_iff.mpr sub] at h
  contradiction

private def Group.ok : Group → Bool
  | .first x => green x && decide (2 ≤ x.nodes.length)
  | .four => true
  | .triple x y => green x && green y

private theorem checked {a : Group} (m : a ∈ groups) : a.ok = true :=
  List.all_eq_true.mp (by decide +kernel : groups.all Group.ok = true) a m

private theorem noTag (s : Payload w) {a : Group} (m : a ∈ groups) (i) :
    ¬ Enters (unary B w) (a.side i) := by
  have h := checked m
  cases a with
  | first x =>
    simp only [Group.ok,Bool.and_eq_true] at h
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact Eight.cleanB.avoid s
    exact fun e => clear h.1 (into (EJ.hasRoot _) e)
  | four => exact fun e => Eight.green (into (EJ.hasRoot _) e)
  | triple x y =>
    simp only [Group.ok,Bool.and_eq_true] at h
    obtain ⟨cx,cy⟩ := h
    have pureSide : ¬ Has ((Group.triple x y).side i) := by
      rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
      · exact clear cx
      · exact clear cy
      exact Eight.green
    exact fun e => pureSide (into (EJ.hasRoot _) e)

theorem mark (m : T ∈ front z) : Enters z T := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  exact main _

theorem valid (r : Shift.Order p Y w) (m : T ∈ front (unary B w)) :
    Eight.permit Small.hit p Y w .bgg (real T) := by
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp m
  have h := checked mem
  cases a with
  | first x =>
    simp only [Group.ok,Bool.and_eq_true] at h
    exact NineTime.blue r (EChain.self (leaf B)) (.inl Eight.cleanB)
      (ys:=fun _ : Fin 1 => x) (fun _ => clear h.1) (by decide)
  | four => exact NineTime.pure r (ys:=fun _ : Fin 4 => leaf C) (fun _ => Eight.green)
  | triple x y =>
    simp only [Group.ok,Bool.and_eq_true] at h
    obtain ⟨cx,cy⟩ := h
    apply NineTime.pure r
    intro i
    rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
    · exact clear cx
    · exact clear cy
    exact Eight.green

private def fits (x y : Bi) := Alphabet.fits (Patterns.realize x) (Patterns.realize y)

private def possible (a b : Group) : Bool :=
  decide (a.width ≤ b.width ∧ ∀ i j : Fin a.width, ∃ k l : Fin b.width,
    (i = j ∨ k ≠ l) ∧ fits (a.side i) (b.side k) = true ∧ fits (a.side j) (b.side l) = true)

private theorem necessary {a b : Group} (e : Fits a.side b.side) : possible a b = true := by
  have sub {x y : Bi} (h : Enters x y) : fits x y = true := by
    unfold fits
    rw [Patterns.realize_eq,Patterns.realize_eq]
    exact Alphabet.fits_iff.mpr ((NativeBranches.exact ..).mp h)
  apply decide_eq_true
  refine ⟨e.le,?_⟩
  obtain ⟨f,inj,h⟩ := e
  exact fun i j => ⟨f i,f j,or_iff_not_imp_right.mpr (fun eq => inj (not_not.mp eq)),
    sub (h i),sub (h j)⟩

private def test : Nat → List Group → Bool
  | _,[] => true
  | t,a::as => decide (5+((List.finRange a.width).map fun i => (a.side i).nodes.length).sum ≤ t) &&
    as.all (fun b => !(possible a b)) && test (t+1) as

private theorem native (s : Payload w) {t : Nat} {as : List Group}
    (sub : ∀ a ∈ as, a ∈ groups) (h : test t as = true) :
    Legal Enters (fun x => x.nodes.length) t (as.map fun a => frame (unary B w) a.side) := by
  induction as generalizing t with
  | nil => trivial
  | cons a as ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      Bool.not_eq_true'] at h
    refine ⟨?_,?_,ih (fun b m => sub b (.tail _ m)) h.2⟩
    · dsimp only
      rw [T5.frameSize s.size]
      exact h.1.1
    intro T m cmp
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp m
    have yes := necessary (frameMatch s.size (noTag s (sub b (.tail _ mem))) cmp)
    exact Bool.false_ne_true ((h.1.2 b mem).symm.trans yes)

set_option maxHeartbeats 1000000 in
theorem play (s : Payload w) : TreeLegal 9 ((front (unary B w)).map real) :=
  transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _)
    (native s (fun _ h => h) (by decide +kernel : test 9 groups = true))


theorem root (s : Payload w) (m : T ∈ front (unary B w)) : ¬ Enters T (unary B w) := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  exact MixedOrder.larger s.size _

theorem pair (s : Payload w) (m : T ∈ front (unary B w))
    (lim : Enters (unary B w) H → Enters H (unary B w)) :
    ¬ Enters T (T5.pair (unary B w) H) := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  intro e
  have le := (EightGreen.shortMatch (ys:=fun _ : Fin 1 => H) s.size (fun _ => lim) e).le
  cases a <;> contradiction

theorem single (s : Payload w) (m : T ∈ front (unary B w)) :
    ¬ Enters T (unary C (unary B w)) :=
  fun e => pair s m (H:=unary B w) id (into e (EightFour.pairStem _ _))

theorem two (s : Payload w) (m : T ∈ front (unary B w)) (c : Shift.Clean H) :
    ¬ Enters T (EightFour.two (unary B w) H) := by
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp m
  intro e
  have cmp := ShiftOrder.single s (c.avoid s) (ys:=fun _ : Fin 1 => leaf C)
    (fun _ => Eight.green) e
  have le := cmp.le
  cases a with
  | four | triple => contradiction
  | first x =>
    have ok := checked mem
    simp only [Group.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨f,_,sub⟩ := MixedOrder.cancel (ShiftOrder.changeSide (X:=leaf B) (EChain.self _)
      (ys:=fun _ : Fin 1 => leaf C) (fun _ => Eight.green) cmp (EChain.self (leaf B)))
    have tiny : x.nodes.length ≤ 1 := EChain.mono (sub 0)
    omega

#print axioms valid
#print axioms play
#print axioms pair
#print axioms two
end TreeThree.NinePrefix
