import proofs.Basic

/-!
Finite, executable enumeration of the numbered meet trees in Barstein's
`TreeResearch` model. We generate only the strict upper triangle of a meet
table. Reflection supplies the lower triangle and idempotence the diagonal.
Labels are attached only after a table passes the tree axioms. Different
numberings are retained, so the completeness statement is literal membership.
-/

namespace Alphabet
open TreeResearch

private def values (n : Nat) : List (Fin n) := List.ofFn id

private theorem mem_values {n : Nat} (x : Fin n) : x ∈ values n :=
  List.mem_ofFn.mpr ⟨x, rfl⟩

/-- All functions on a finite initial segment with values in a given list. -/
private def vectors {α : Type} (xs : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n+1 => (vectors xs n).flatMap fun tail =>
    xs.map fun head => Fin.cases (motive := fun _ => α) head tail

private theorem mem_vectors {α : Type} {xs : List α} (all : ∀ x, x ∈ xs)
    {n : Nat} (f : Fin n → α) : f ∈ vectors xs n := by
  induction n with
  | zero =>
    rw [vectors, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [vectors, List.mem_flatMap]
    refine ⟨fun i => f i.succ, ih _, List.mem_map.mpr ⟨f 0, all _, ?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

private def extend {α : Type} {n : Nat} (a : α) (r : Fin n → α)
    (m : Fin n → Fin n → α) : Fin (n+1) → Fin (n+1) → α :=
  Fin.cases (motive := fun _ => Fin (n+1) → α)
    (Fin.cases (motive := fun _ => α) a r)
    (fun i => Fin.cases (motive := fun _ => α) (r i) (m i))

private def tables {α : Type} (xs : List α) :
    (n : Nat) → (Fin n → α) → List (Fin n → Fin n → α)
  | 0, _ => [Fin.elim0]
  | n+1, d => (tables xs n (fun i => d i.succ)).flatMap fun m =>
    (vectors xs n).map fun r => extend (d 0) r m

private theorem mem_tables {α : Type} {xs : List α} (all : ∀ x, x ∈ xs)
    {n : Nat} (d : Fin n → α) (m : Fin n → Fin n → α)
    (diag : ∀ x, m x x = d x) (symm : ∀ x y, m x y = m y x) :
    m ∈ tables xs n d := by
  induction n with
  | zero =>
    rw [tables, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [tables, List.mem_flatMap]
    refine ⟨fun i j => m i.succ j.succ, ih _ _ (fun _ => diag _) (fun _ _ => symm _ _),
      List.mem_map.mpr ⟨fun j => m 0 j.succ, mem_vectors all _, ?_⟩⟩
    funext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (diag 0).symm
    · rfl
    · exact symm _ _
    · rfl

private abbrev Laws {n : Nat} (m : Fin n → Fin n → Fin n) : Prop :=
  (∀ i, m i i = i) ∧ (∀ i j, m i j = m j i) ∧
  (∀ i j k, m (m i j) k = m i (m j k)) ∧
  (∀ i j k, m i k = i → m j k = j → m i j = i ∨ m j i = j)

private def layer (q n : Nat) : List (Tree q) :=
  (tables (values n) n id).flatMap fun m =>
    if h : 0 < n ∧ Laws m then
      (vectors (values q) n).map fun c =>
        ⟨n, h.1, c, m, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    else []

private theorem mem_layer {q n : Nat} {t : Tree q} : t ∈ layer q n ↔ t.n = n := by
  rw [layer, List.mem_flatMap]
  constructor
  · rintro ⟨m, _, ht⟩
    split at ht
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht
      rfl
    · contradiction
  · rintro rfl
    refine ⟨t.meet, mem_tables mem_values id _ t.idem t.comm, ?_⟩
    rw [dif_pos (show 0 < t.n ∧ Laws t.meet from
      ⟨t.nonempty, t.idem, t.comm, t.assoc, t.ancestorsLinear⟩)]
    exact List.mem_map.mpr ⟨t.colour, mem_vectors mem_values _, rfl⟩

/-- All trees with palette size q and at most n vertices. -/
def symbols (q n : Nat) : List (Tree q) :=
  (List.range (n+1)).flatMap (layer q)

theorem mem_symbols {q n : Nat} {t : Tree q} : t ∈ symbols q n ↔ t.n ≤ n := by
  simp [symbols, List.mem_flatMap, mem_layer, Nat.lt_succ_iff]

/-- At each position remove the chosen image from the list. This
avoids building the full Cartesian product before the injectivity check. -/
private def injections {m : Nat} : (n : Nat) → List (Fin m) → List (Fin n → Fin m)
  | 0, _ => [Fin.elim0]
  | n+1, xs => xs.flatMap fun x =>
    (injections n (xs.erase x)).map fun f =>
      Fin.cases (motive := fun _ => Fin m) x f

private theorem mem_injections {n m : Nat} {xs : List (Fin m)} (f : Fin n → Fin m)
    (inj : ∀ {x y}, f x = f y → x = y) (mem : ∀ i, f i ∈ xs) :
    n ≤ xs.length ∧ f ∈ injections n xs := by
  induction n generalizing xs with
  | zero =>
    refine ⟨Nat.zero_le _, ?_⟩
    rw [injections, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    have tail (i : Fin n) : f i.succ ∈ xs.erase (f 0) :=
      (List.mem_erase_of_ne (fun h => Fin.succ_ne_zero i (inj h))).mpr (mem _)
    obtain ⟨bound, rest⟩ := ih (fun i => f i.succ)
      (fun h => Fin.ext (Nat.succ.inj (congrArg Fin.val (inj h)))) tail
    rw [List.length_erase_of_mem (mem 0)] at bound
    have pos := List.length_pos_of_mem (mem 0)
    refine ⟨by omega, ?_⟩
    rw [injections, List.mem_flatMap]
    refine ⟨f 0, mem 0, List.mem_map.mpr ⟨fun i => f i.succ, rest, ?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

private abbrev IsMap {q : Nat} (s t : Tree q) (f : Fin s.n → Fin t.n) : Prop :=
  (∀ i j, f i = f j → i = j) ∧
  (∀ i, t.colour (f i) = s.colour i) ∧
  (∀ i j, f (s.meet i j) = t.meet (f i) (f j))

/-- Reject oversized sources before generating any candidate maps. -/
def fits {q : Nat} (s t : Tree q) : Bool :=
  decide (s.n ≤ t.n) && (injections s.n (values t.n)).any fun f => decide (IsMap s t f)

theorem fits_iff {q : Nat} {s t : Tree q} : fits s t = true ↔ Nonempty (Embedding s t) := by
  rw [fits, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨_, f, _, hf⟩
    obtain ⟨inj, labels, meets⟩ := of_decide_eq_true hf
    exact ⟨⟨f, fun {_ _} => inj _ _, labels, meets⟩⟩
  · rintro ⟨e⟩
    obtain ⟨bound, mem⟩ := mem_injections e.f e.inj (fun _ => mem_values _)
    rw [values, List.length_ofFn] at bound
    exact ⟨bound, e.f, mem, decide_eq_true ⟨fun _ _ => e.inj, e.label, e.infimum⟩⟩

/-- Fixing the root first reduces the table search at size n+1 from
(n+1)^(n(n+1)/2) to (n+1)^(n(n-1)/2). -/
def rooted (q n : Nat) : List (Tree q) :=
  (tables (values (n+1)) n Fin.succ).flatMap fun a =>
    let m := extend 0 (fun _ => 0) a
    if h : Laws m then
      (vectors (values q) (n+1)).map fun c =>
        ⟨n+1,Nat.succ_pos _,c,m,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
    else []

theorem mem_rooted {q n : Nat} (T : Tree q) (size : T.n = n+1)
    (zero : ∀ x, T.meet ⟨0,T.nonempty⟩ x = ⟨0,T.nonempty⟩) : T ∈ rooted q n := by
  cases T with
  | mk m pos c inf idem comm assoc lin =>
    change m = n+1 at size
    subst m
    change ∀ x, inf 0 x = 0 at zero
    let a (i j : Fin n) := inf i.succ j.succ
    have eq : extend 0 (fun _ => 0) a = inf := by
      funext i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (zero _).symm
      · exact (zero _).symm
      · exact ((comm _ _).trans (zero _)).symm
      · rfl
    rw [rooted,List.mem_flatMap]
    refine ⟨a,mem_tables mem_values Fin.succ a (fun i => idem _) (fun i j => comm _ _),?_⟩
    dsimp only
    have law : Laws (extend 0 (fun _ => 0) a) := by
      rw [eq]
      exact ⟨idem,comm,assoc,lin⟩
    rw [dif_pos law]
    refine List.mem_map.mpr ⟨c,mem_vectors mem_values _,?_⟩
    congr 1

end Alphabet
