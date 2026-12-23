import TreeThree.OpeningTwo

/-! Opening E₀. A complete four-vertex continuation table, up to moving
the root to address zero. All embeddings are for unordered meet trees. -/
namespace TreeThree.OpeningFour
open TreeResearch GlobalExchange Small Opening Alphabet
open OpeningHC (D E₀)
open FriedmanOrderBridge (TREE)

inductive Shape
  | path | star | stem | bent

private def meet4 (s : Shape) (i j : Fin 4) : Fin 4 :=
  if i = j then i else match s with
  | .path => if i.val ≤ j.val then i else j
  | .star => 0
  | .stem => if i = 0 ∨ j = 0 then 0 else 1
  | .bent => if i.val ≥ 2 ∧ j.val ≥ 2 then 2 else 0

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- In the bent fork the longer arm occupies addresses 2 and 3. -/
def four (s : Shape) (a b c d : Bit) : Bi where
  n := 4
  nonempty := by decide
  colour i := if i=0 then a else if i=1 then b else if i=2 then c else d
  meet := meet4 s
  idem := by cases s <;> decide
  comm := by cases s <;> decide
  assoc := by cases s <;> decide
  ancestorsLinear := by cases s <;> decide

def chains : List Bi :=
  [four .star 0 0 0 0, four .stem 1 0 0 0, four .path 1 1 0 0, four .path 1 1 1 0,
   four .star 1 0 0 0, four .stem 1 1 0 0, four .bent 1 0 0 0, four .bent 1 0 1 0]
def groupJ : List Bi := [four .star 1 0 0 1, four .star 1 0 1 1]
def groupK : List Bi := [four .bent 1 1 0 0, four .bent 1 0 1 1]
def groupL : List Bi := [four .stem 1 1 0 1, four .bent 1 1 1 0]
def menu := chains ++ groupJ ++ groupK ++ groupL

def span (x : Bi) :=
  !marked x || fits E₀.1 x || fits E₀.2 x || menu.any (fits x)

def eligible (x : Bi) :=
  decide (x.n = 4) && marked x && !fits E₀.1 x && !fits E₀.2 x

theorem certified : menu.all eligible = true := by decide +kernel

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

private def test (x : Bi) (h : Nat × Nat) : Bool :=
  match h.1 with
  | 0 => !marked x
  | 1 => checkMap E₀.1 x h.2
  | 2 => checkMap E₀.2 x h.2
  | i+3 => match menu[i]? with
    | none => false
    | some y => checkMap x y h.2

private theorem correct {x : Bi} {h : Nat × Nat} (e : test x h = true) : span x = true := by
  simp only [span,Bool.or_eq_true,List.any_eq_true]
  unfold test at e
  split at e
  · exact .inl (.inl (.inl e))
  · exact .inl (.inl (.inr (soundMap e)))
  · exact .inl (.inr (soundMap e))
  · split at e
    · contradiction
    · next y m => exact .inr ⟨y,List.mem_of_getElem? m,soundMap e⟩

private def suggest (x : Bi) : Nat × Nat := Id.run do
  if !marked x then return (0,0)
  let find (s t : Bi) := (List.range (t.n^s.n)).find? (checkMap s t)
  if let some k := find E₀.1 x then return (1,k)
  if let some k := find E₀.2 x then return (2,k)
  for (y,i) in menu.zipIdx do
    if let some k := find x y then return (3+i,k)
  return (0,0)

private def audit : List Bi → List (Nat × Nat) → Bool
  | [], [] => true
  | x::xs, h::hs => test x h && audit xs hs
  | _, _ => false

private theorem audited {xs : List Bi} {hs : List (Nat × Nat)} (h : audit xs hs = true) :
    xs.all span = true := by
  induction xs generalizing hs with
  | nil => rfl
  | cons x xs ih =>
    cases hs with
    | nil => contradiction
    | cons y ys =>
      rw [audit,Bool.and_eq_true] at h
      rw [List.all_cons,correct h.1,ih h.2]
      rfl

elab "smallMapsForE" : term => pure (Lean.toExpr ((symbols 2 3).map suggest))
elab "largeMapsForE" : term => pure (Lean.toExpr ((rooted 2 3).map suggest))

theorem small : (symbols 2 3).all span = true :=
  audited (hs:=smallMapsForE) (by decide +kernel)
theorem large : (rooted 2 3).all span = true :=
  audited (hs:=largeMapsForE) (by decide +kernel)

end TreeThree.OpeningFour
