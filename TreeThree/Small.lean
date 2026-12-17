import TreeThree.Alphabet
import MultiOrder

/-! Canonical two-colour patterns of sizes two and three. An edge in
these patterns can match a longer path. A fork must match a meet. -/
namespace TreeThree.Small
open TreeResearch MultiOrder

abbrev Bi := TreeResearch.Tree 2
abbrev Bit := Fin 2
abbrev V (T : Bi) := Fin T.n
abbrev E (S T : Bi) := Nonempty (Embedding S T)
abbrev hit (T : Bi) := ¬Only 1 T
def marked (T : Bi) := !(decide (∀ i, T.colour i = 1))
theorem marked_iff (T : Bi) : marked T = true ↔ hit T := by simp [marked,hit,Only]

def edge (a b : Bit) : Bi where
  n := 2
  nonempty := by decide
  colour i := if i=0 then a else b
  meet i j := if i.val ≤ j.val then i else j
  idem := by decide
  comm := by decide
  assoc := by decide
  ancestorsLinear := by decide

private def inf3 (branch : Bool) (i j : Fin 3) : Fin 3 :=
  if branch then if i=j then i else 0 else if i.val ≤ j.val then i else j

def three (fork : Bool) (a b c : Bit) : Bi where
  n := 3
  nonempty := by decide
  colour i := if i=0 then a else if i=1 then b else c
  meet := inf3 fork
  idem := by cases fork <;> decide
  comm := by cases fork <;> decide
  assoc := by cases fork <;> decide
  ancestorsLinear := by cases fork <;> decide

abbrev path := three false
abbrev fan := three true

def Above (T : Bi) (x y : V T) := T.meet x y = x ∧ x ≠ y

theorem above_trans {T : Bi} {x y z : V T} (h : Above T x y) (g : Above T y z) :
    Above T x z := by
  have a := T.assoc x y z
  rw [h.1,g.1,h.1] at a
  refine ⟨a,fun e => ?_⟩
  have t := g.1
  rw [← e,T.comm,h.1] at t
  exact h.2 t

private theorem two_cases (i : Fin 2) : i=0 ∨ i=1 := (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i
private theorem three_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 :=
  (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i

theorem edge_iff {a b : Bit} {T : Bi} :
    E (edge a b) T ↔ ∃ x y, T.colour x = a ∧ T.colour y = b ∧ Above T x y := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.f (0 : Fin 2),e.f (1 : Fin 2),e.label (0 : Fin 2),e.label (1 : Fin 2),(e.infimum (0 : Fin 2) (1 : Fin 2)).symm,
      fun h => (by decide : (0 : Fin 2) ≠ 1) (e.inj h)⟩
  · rintro ⟨x,y,hx,hy,h,ne⟩
    let f (i : Fin 2) := if i.val=0 then x else y
    refine ⟨⟨f,?_,?_,?_⟩⟩
    · intro i j
      rcases two_cases i with rfl|rfl <;> rcases two_cases j with rfl|rfl <;>
        first | exact fun _ => rfl | exact fun e => (ne e).elim | exact fun e => (ne e.symm).elim
    · intro i
      rcases two_cases i with rfl|rfl
      · exact hx
      · exact hy
    · intro i j
      rcases two_cases i with rfl|rfl <;> rcases two_cases j with rfl|rfl
      · exact (T.idem x).symm
      · exact h.symm
      · exact ((T.comm y x).trans h).symm
      · exact (T.idem y).symm

def pattern (T : Bi) (branch : Bool) (x y z : V T) :=
  Above T x y ∧ Above T x z ∧ y ≠ z ∧ T.meet y z = (if branch then x else y)

theorem three_iff {a b c : Bit} {T : Bi} {branch : Bool} :
    E (three branch a b c) T ↔
    ∃ x y z, T.colour x = a ∧ T.colour y = b ∧ T.colour z = c ∧ pattern T branch x y z := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.f (0 : Fin 3),e.f (1 : Fin 3),e.f (2 : Fin 3),e.label (0 : Fin 3),e.label (1 : Fin 3),e.label (2 : Fin 3),
      ⟨?_, fun h => (by decide : (0 : Fin 3) ≠ 1) (e.inj h)⟩,
      ⟨?_, fun h => (by decide : (0 : Fin 3) ≠ 2) (e.inj h)⟩,
      fun h => (by decide : (1 : Fin 3) ≠ 2) (e.inj h),?_⟩
    · cases branch <;> exact (e.infimum (0 : Fin 3) (1 : Fin 3)).symm
    · cases branch <;> exact (e.infimum (0 : Fin 3) (2 : Fin 3)).symm
    · cases branch <;> exact (e.infimum (1 : Fin 3) (2 : Fin 3)).symm
  · rintro ⟨x,y,z,hx,hy,hz,⟨xy,nxy⟩,⟨xz,nxz⟩,nyz,yz⟩
    let f (i : Fin 3) := if i.val=0 then x else if i.val=1 then y else z
    refine ⟨⟨f,?_,?_,?_⟩⟩
    · intro i j
      rcases three_cases i with rfl|rfl|rfl <;> rcases three_cases j with rfl|rfl|rfl
      · exact fun _ => rfl
      · exact fun e => (nxy e).elim
      · exact fun e => (nxz e).elim
      · exact fun e => (nxy e.symm).elim
      · exact fun _ => rfl
      · exact fun e => (nyz e).elim
      · exact fun e => (nxz e.symm).elim
      · exact fun e => (nyz e.symm).elim
      · exact fun _ => rfl
    · intro i
      rcases three_cases i with rfl|rfl|rfl
      · exact hx
      · exact hy
      · exact hz
    · intro i j
      rcases three_cases i with rfl|rfl|rfl <;> rcases three_cases j with rfl|rfl|rfl
      · cases branch <;> exact (T.idem x).symm
      · cases branch <;> exact xy.symm
      · cases branch <;> exact xz.symm
      · cases branch <;> exact ((T.comm y x).trans xy).symm
      · cases branch <;> exact (T.idem y).symm
      · cases branch <;> exact yz.symm
      · cases branch <;> exact ((T.comm z x).trans xz).symm
      · cases branch <;> exact ((T.comm z y).trans yz).symm
      · cases branch <;> exact (T.idem z).symm

theorem path_iff {a b c : Bit} {T : Bi} :
    E (path a b c) T ↔ ∃ x y z, T.colour x=a ∧ T.colour y=b ∧ T.colour z=c ∧
      Above T x y ∧ Above T y z := by
  rw [three_iff]
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,xy,_,ne,yz⟩
    exact ⟨x,y,z,hx,hy,hz,xy,yz,ne⟩
  · rintro ⟨x,y,z,hx,hy,hz,xy,yz⟩
    exact ⟨x,y,z,hx,hy,hz,xy,above_trans xy yz,yz.2,yz.1⟩

end TreeThree.Small
