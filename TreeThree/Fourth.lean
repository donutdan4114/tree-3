import TreeThree.OpeningRename

/-! A reusable turn-four certificate. Check suggested maps in the
kernel, cover smaller choices, then characterize the optimum by the
residual maxima of the table rows. -/
namespace TreeThree.Fourth
open TreeResearch GlobalExchange Small Opening Alphabet Pairs

def span (q : Pair) (menu : List Bi) (x : Bi) :=
  !marked x || fits q.1 x || fits q.2 x || menu.any (fits x)

def eligible (q : Pair) (x : Bi) :=
  decide (x.n = 4) && marked x && !fits q.1 x && !fits q.2 x

/- Each hint selects a disjunct and at most four image addresses.
The elaborator only suggests maps. The kernel checks each map and
the alignment of the entire list with the exhaustive enumeration. -/
private def checkMap (s t : Bi) (z : Nat) : Bool :=
  let f (i : V s) : V t := ⟨(z / t.n^i.val) % t.n, Nat.mod_lt _ t.nonempty⟩
  decide ((∀ i, t.colour (f i) = s.colour i) ∧
    (∀ i j, f i = f j → i = j) ∧
    (∀ i j, f (s.meet i j) = t.meet (f i) (f j)))

private theorem soundMap {s t : Bi} {z : Nat} (h : checkMap s t z = true) : fits s t = true := by
  unfold checkMap at h
  dsimp only at h
  obtain ⟨label,inj,m⟩ := of_decide_eq_true h
  exact fits_iff.mpr ⟨⟨_,fun {_ _} => inj _ _,label,m⟩⟩

private def test (q : Pair) (menu : List Bi) (x : Bi) (h : Nat × Nat) : Bool :=
  match h.1 with
  | 0 => !marked x
  | 1 => checkMap q.1 x h.2
  | 2 => checkMap q.2 x h.2
  | i+3 => match menu[i]? with
    | none => false
    | some y => checkMap x y h.2

private theorem correct {q : Pair} {menu : List Bi} {x : Bi} {h : Nat × Nat} (e : test q menu x h = true) : span q menu x = true := by
  simp only [span,Bool.or_eq_true,List.any_eq_true]
  unfold test at e
  split at e
  · exact .inl (.inl (.inl e))
  · exact .inl (.inl (.inr (soundMap e)))
  · exact .inl (.inr (soundMap e))
  · split at e
    · contradiction
    · next y m => exact .inr ⟨y,List.mem_of_getElem? m,soundMap e⟩

def suggest (q : Pair) (menu : List Bi) (x : Bi) : Nat × Nat := Id.run do
  if !marked x then return (0,0)
  let find (s t : Bi) := (List.range (t.n^s.n)).find? (checkMap s t)
  if let some k := find q.1 x then return (1,k)
  if let some k := find q.2 x then return (2,k)
  for (y,i) in menu.zipIdx do
    if let some k := find x y then return (3+i,k)
  return (0,0)

private def audit (q : Pair) (menu : List Bi) : List Bi → List (Nat × Nat) → Bool
  | [], [] => true
  | x::xs, h::hs => test q menu x h && audit q menu xs hs
  | _, _ => false

theorem audited (q : Pair) (menu : List Bi) {xs : List Bi} {hs : List (Nat × Nat)} (h : audit q menu xs hs = true) :
    xs.all (span q menu) = true := by
  induction xs generalizing hs with
  | nil => rfl
  | cons x xs ih =>
    cases hs with
    | nil => contradiction
    | cons y ys =>
      rw [audit,Bool.and_eq_true] at h
      rw [List.all_cons,correct h.1,ih h.2]
      rfl

theorem valid {q : Pair} {menu : List Bi} (certified : menu.all (eligible q) = true) {P : Bi} (m : P ∈ menu) : P.n = 4 ∧ after hit q P := by
  have ok := List.all_eq_true.mp certified _ m
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,marked_iff,Bool.not_eq_true',
    Bool.eq_false_iff,fits_iff] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,fun h => ok.1.2 (fits_iff.mpr h),fun h => ok.2 (fits_iff.mpr h)⟩

private theorem unpack {q : Pair} {menu : List Bi} {T : Bi} (ok : span q menu T = true) (h : after hit q T) :
    ∃ P ∈ menu, E T P := by
  simp only [span,(marked_iff _).mpr h.1,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,fits_iff,h.2.1,h.2.2,false_or,List.any_eq_true] at ok
  exact ok

/-- A smaller move may always be enlarged to a listed tree.
This costs no suffix moves, by transitivity of embeddings. -/
theorem cover {q : Pair} {menu : List Bi}
    (small : (symbols 2 3).all (span q menu) = true)
    (large : (rooted 2 3).all (span q menu) = true)
    {T : Bi} (size : T.n ≤ 4) (h : after hit q T) :
    ∃ P ∈ menu, E T P := by
  by_cases low : T.n ≤ 3
  · exact unpack (List.all_eq_true.mp small _ (mem_symbols.mpr low)) h
  obtain ⟨U,m,⟨a⟩,⟨b⟩⟩ := OpeningRename.listed (T:=T) (n:=3) (by omega)
  have hu : after hit q U := by
    refine ⟨fun bad => h.1 (fun i => (a.label i).symm.trans (bad (a.f i))),?_,?_⟩
    · rintro ⟨k⟩
      exact h.2.1 ⟨b.comp k⟩
    · rintro ⟨k⟩
      exact h.2.2 ⟨b.comp k⟩
  obtain ⟨P,z,⟨g⟩⟩ := unpack (List.all_eq_true.mp large U m) hu
  exact ⟨P,z,⟨g.comp a⟩⟩

noncomputable def residual (q : Pair) (P : Bi) := peak 5 (fun T => after hit q T ∧ ¬ E P T)

/-- A bound for q is equivalent to one inequality per row of the table. -/
theorem split {q : Pair} {menu : List Bi}
    (legalRows : ∀ {P : Bi}, P ∈ menu → P.n = 4 ∧ after hit q P)
    (covers : ∀ {T : Bi}, T.n ≤ 4 → after hit q T → ∃ P ∈ menu, E T P)
    (n : Nat) :
    score hit q ≤ n ↔ ∀ P ∈ menu, 1 + residual q P ≤ n := by
  constructor
  · intro h P m
    obtain ⟨size,legal⟩ := legalRows m
    obtain ⟨xs,ok,all,len⟩ := (peakSpec 5 (fun T => after hit q T ∧ ¬ E P T)).1
    have play : TreeLegal 4 (P::xs) := ⟨size.le,fun _ k => (all _ k).2,ok⟩
    have cap : (P::xs).length ≤ score hit q := by
      apply (peakSpec 4 (after hit q)).2 _ play
      intro T k
      rcases List.mem_cons.mp k with rfl|k
      · exact legal
      exact (all _ k).1
    rw [List.length_cons,len] at cap
    unfold residual
    omega
  · intro h
    unfold score
    obtain ⟨xs,ok,all,len⟩ := (peakSpec 4 (after hit q)).1
    rw [←len]
    cases xs with
    | nil => exact Nat.zero_le _
    | cons T ts =>
      obtain ⟨P,m,⟨a⟩⟩ := covers ok.1 (all T (.head _))
      have cap : ts.length ≤ residual q P := by
        apply (peakSpec 5 (fun X => after hit q X ∧ ¬ E P X)).2 _ ok.2.2
        intro X k
        refine ⟨all _ (.tail _ k),?_⟩
        rintro ⟨b⟩
        exact ok.2.1 X k ⟨b.comp a⟩
      have := h P m
      rw [List.length_cons]
      omega

end TreeThree.Fourth
