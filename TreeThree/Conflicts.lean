import TreeThree.TurnChoices

/-!
For each candidate at a position, charge the full budget when the
actual move embeds into the candidate, then charge one per later
conflict with the candidate. Transitivity makes this test sound even
for different numberings. The candidate equal to the move detects
every violation. Indices count the positions remaining to the right.
-/
namespace TreeThree.Conflicts
open TreeResearch TurnChoices

abbrev Check := Nat → Move → Nat

def total (c : Check) : List Move → Nat
  | [] => 0
  | x::xs => c xs.length x + total c xs

def hit : Move → Move → Bool
  | none, none => true
  | some a, some b => Alphabet.fits b a
  | _, _ => false

private theorem self (x : Move) : hit x x = true := by
  cases x with
  | none => rfl
  | some t =>
    exact Alphabet.fits_iff.mpr ⟨⟨id,fun h => h,fun _ => rfl,fun _ _ => rfl⟩⟩

private theorem preserve {a b y : Move} (same : hit a b = true)
    (good : legal b y = true) : legal a y = true := by
  cases a <;> cases b <;> cases y <;> first | rfl | contradiction | skip
  apply realPair.mpr
  rintro ⟨e⟩
  obtain ⟨f⟩ := Alphabet.fits_iff.mp same
  exact realPair.mp good ⟨e.comp f⟩

def check (N i : Nat) (a : Move) : Check := fun j b =>
  if i < j then 0
  else if j = i then (if hit a b then N else 0)
  else if legal a b then 0 else 1

def checks (N : Nat) : List (List Move) → List Check
  | [] => []
  | f::fs => f.map (check N fs.length) ++ checks N fs

private theorem widths {fs : List (List Move)} {xs : List Move}
    (valid : List.Forall₂ (fun f x => x ∈ f) fs xs) : fs.length = xs.length := by
  induction valid with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem earlier {N j : Nat} {fs : List (List Move)} {c : Check}
    (mem : c ∈ checks N fs) (before : fs.length ≤ j) (y : Move) : c j y = 0 := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    rw [List.length_cons] at before
    rcases List.mem_append.mp mem with new|old
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp new
      exact if_pos (show fs.length < j by omega)
    · exact ih old (by omega)

private theorem later (N i : Nat) (a : Move) (xs : List Move) (after : xs.length ≤ i) :
    total (check N i a) xs ≤ xs.length ∧
      (total (check N i a) xs = 0 ↔ ∀ y ∈ xs, legal a y = true) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.length_cons] at after
    obtain ⟨le,zero⟩ := ih (by omega)
    have one : check N i a xs.length x = if legal a x then 0 else 1 := by
      rw [check,if_neg (by omega),if_neg (by omega)]
    rw [total,one,List.length_cons,List.forall_mem_cons]
    cases h : legal a x <;> simp [zero] <;> omega

private theorem current (N : Nat) (a x : Move) (xs : List Move) :
    total (check N xs.length a) (x::xs) =
      (if hit a x then N else 0) + total (check N xs.length a) xs := by
  rw [total]
  congr 1
  simp [check]

theorem bounded {N : Nat} {fs : List (List Move)} {xs : List Move}
    (len : fs.length ≤ N) (valid : List.Forall₂ (fun f x => x ∈ f) fs xs)
    (c : Check) (h : c ∈ checks N fs) : total c xs ≤ 2*N := by
  induction valid with
  | nil => exact Nat.zero_le _
  | @cons f x fs xs hx rest ih =>
    rw [List.length_cons] at len
    have eq := widths rest
    rcases List.mem_append.mp h with new|old
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp new
      rw [eq,current]
      have le := (later N xs.length a xs (Nat.le_refl _)).1
      split <;> omega
    · rw [total,earlier old (Nat.le_of_eq eq),Nat.zero_add]
      exact ih (by omega) old

theorem exact {N : Nat} {fs : List (List Move)} {xs : List Move}
    (len : fs.length ≤ N) (valid : List.Forall₂ (fun f x => x ∈ f) fs xs) :
    (∀ c ∈ checks N fs, total c xs ≤ N) ↔ xs.Pairwise (fun a b => legal a b = true) := by
  induction valid with
  | nil => simp [checks]
  | @cons f x fs xs hx rest ih =>
    rw [List.length_cons] at len
    have eq := widths rest
    rw [List.pairwise_cons]
    constructor
    · intro all
      constructor
      · have own := all (check N fs.length x)
          (List.mem_append.mpr (.inl (List.mem_map_of_mem hx)))
        rw [eq,current,self,if_pos rfl] at own
        exact (later N xs.length x xs (Nat.le_refl _)).2.mp (by omega)
      · apply (ih (by omega)).mp
        intro c mem
        have ub := all c (List.mem_append.mpr (.inr mem))
        rwa [total,earlier mem (Nat.le_of_eq eq),Nat.zero_add] at ub
    · rintro ⟨head,tail⟩ c mem
      rcases List.mem_append.mp mem with new|old
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp new
        rw [eq,current]
        obtain ⟨le,zero⟩ := later N xs.length a xs (Nat.le_refl _)
        split
        · rename_i same
          rw [zero.mpr (fun y hy => preserve same (head y hy)),Nat.add_zero]
          exact Nat.le_refl _
        · omega
      · rw [total,earlier old (Nat.le_of_eq eq),Nat.zero_add]
        exact (ih (by omega)).mpr tail c old

#print axioms bounded
#print axioms exact
end TreeThree.Conflicts
