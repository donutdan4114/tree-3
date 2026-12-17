import TreeThree.Small

/-! Exhaustive certification of the three possible first patterns and
the six possible followers per pattern. The checks use the kernel.
Numberings and affordable smaller first moves are covered explicitly. -/
namespace TreeThree.Pairs
open Small Alphabet

abbrev Pair := Bi × Bi
def row00 : List Bi :=
  [path 1 1 0, path 1 0 1, fan 1 0 0, fan 0 1 1, path 0 1 1, fan 1 0 1]
def row01 : List Bi :=
  [path 0 0 0, path 1 0 0, path 1 1 0, fan 1 0 0, fan 1 0 1, fan 0 0 0]
def row10 : List Bi :=
  [path 0 0 0, path 0 0 1, path 0 1 1, fan 0 0 0, fan 0 0 1, fan 0 1 1]

def row (p : Bi) (qs : List Bi) : List Pair := qs.map (fun y => (p,y))
def raw := row (edge 0 0) row00 ++ row (edge 0 1) row01 ++ row (edge 1 0) row10

private def complete (p : Bi) (qs : List Bi) :=
  (symbols 2 3).all fun y => !(marked y) || fits p y || qs.any (fits y)

private def first (x : Bi) :=
  !marked x || fits x (edge 0 0) || fits x (edge 0 1) || fits x (edge 1 0)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem firstCheck : (symbols 2 2).all first = true := by decide +kernel
private theorem next00 : complete (edge 0 0) row00 = true := by decide +kernel
private theorem next01 : complete (edge 0 1) row01 = true := by decide +kernel
private theorem next10 : complete (edge 1 0) row10 = true := by decide +kernel

private def acceptable (b : Pair) :=
  decide (b.1.n = 2) && decide (b.2.n = 3) && marked b.1 && marked b.2 && !fits b.1 b.2
private theorem soundCheck : raw.all acceptable = true := by decide +kernel

theorem valid {b : Pair} (h : b ∈ raw) :
    b.1.n = 2 ∧ b.2.n = 3 ∧ hit b.1 ∧ hit b.2 ∧ ¬E b.1 b.2 := by
  have ok := List.all_eq_true.mp soundCheck _ h
  simp only [acceptable,Bool.and_eq_true,decide_eq_true_eq,marked_iff,Bool.not_eq_true',
    Bool.eq_false_iff,fits_iff] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,ok.1.1.2,ok.1.2,fun e => ok.2 (fits_iff.mpr e)⟩

private theorem second {x y p : Bi} {qs : List Bi} (hy : y.n ≤ 3) (vy : hit y)
    (no : ¬E x y) (e : E x p) (c : complete p qs = true)
    (inside : ∀ z ∈ row p qs, z ∈ raw) :
    ∃ b ∈ raw, E x b.1 ∧ E y b.2 := by
  have ok := List.all_eq_true.mp c y (mem_symbols.mpr hy)
  have fail : ¬fits p y = true := by
    intro h
    obtain ⟨f⟩ := e
    obtain ⟨g⟩ := fits_iff.mp h
    exact no ⟨g.comp f⟩
  have v := (marked_iff _).mpr vy
  simp only [v,Bool.not_true,Bool.false_or,Bool.or_eq_true,fail,false_or,List.any_eq_true] at ok
  obtain ⟨z,hz,cmp⟩ := ok
  exact ⟨(p,z),inside _ (List.mem_map.mpr ⟨z,hz,rfl⟩),e,fits_iff.mp cmp⟩

theorem cover {x y : Bi} (hx : x.n ≤ 2) (hy : y.n ≤ 3)
    (vx : hit x) (vy : hit y) (no : ¬E x y) :
    ∃ b ∈ raw, E x b.1 ∧ E y b.2 := by
  have ok := List.all_eq_true.mp firstCheck x (mem_symbols.mpr hx)
  simp only [first,(marked_iff _).mpr vx,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,fits_iff] at ok
  rcases ok with (e|e)|e
  · exact second hy vy no e next00 (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
  · exact second hy vy no e next01 (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))
  · exact second hy vy no e next10 (fun _ h => List.mem_append_right _ h)

#print axioms cover
end TreeThree.Pairs
