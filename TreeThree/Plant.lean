import MultiGlobal

/-! A full game on an unrestricted alphabet, or on a pure colour,
has to spend the entire first budget. -/
namespace TreeThree.Plant
open TreeResearch StandardTree GlobalExchange MultiOrder

variable {q t : Nat}

private def plus (T : Tree q) : Fin (T.n+1) → Fin (T.n+1) → Fin (T.n+1) :=
  Fin.cases (fun _ => 0) (fun i => Fin.cases 0 (fun j => (T.meet i j).succ))

@[simp] private theorem zero (T : Tree q) (x : Fin (T.n+1)) : plus T 0 x = 0 := rfl
@[simp] private theorem zero' (T : Tree q) (x : Fin (T.n+1)) : plus T x 0 = 0 := by
  cases x using Fin.cases <;> rfl
@[simp] private theorem pair (T : Tree q) (x y : Fin T.n) :
    plus T x.succ y.succ = (T.meet x y).succ := rfl

def grow (c : Fin q) (T : Tree q) : Tree q where
  n := T.n+1
  nonempty := Nat.succ_pos _
  colour := Fin.cases c T.colour
  meet := plus T
  idem := by intro x; cases x using Fin.cases <;> simp [T.idem]
  comm := by
    intro x y
    cases x using Fin.cases <;> cases y using Fin.cases <;> simp [T.comm]
  assoc := by
    intro x y z
    cases x using Fin.cases <;> cases y using Fin.cases <;> cases z using Fin.cases <;>
      simp [T.assoc]
  ancestorsLinear := by
    intro x y z
    cases x using Fin.cases <;> cases y using Fin.cases <;> cases z using Fin.cases <;>
      simp
    · intro e; exact (Fin.succ_ne_zero _ e.symm).elim
    exact T.ancestorsLinear _ _ _

def enter (c : Fin q) (T : Tree q) : Embedding T (grow c T) :=
  ⟨Fin.succ,fun {_ _} h => Fin.succ_inj.mp h,fun _ => rfl,fun _ _ => rfl⟩

theorem full {c : Fin q} {x : Tree q} {xs : List (Tree q)}
    (play : TreeLegal t (x::xs)) (pure : Permit (Only c) (x::xs))
    (opt : (x::xs).length = peak t (fun _ : Tree 1 => True)) : x.n = t := by
  have size := play.1
  apply Classical.byContradiction
  intro ne
  have ok : TreeLegal t (grow c x::x::xs) := by
    refine ⟨show x.n+1 ≤ t by omega,?_,relax play (by omega)⟩
    intro y m
    rintro ⟨e⟩
    rcases List.mem_cons.mp m with rfl|m
    · have h : y.n+1 ≤ y.n := NativeChildren.finiteInjection e.f (fun _ _ => e.inj)
      omega
    exact play.2.1 _ m ⟨e.comp (enter c x)⟩
  have cap := (peakSpec t (Inside (fun _ : Tree q => True) (Only c))).2 _ ok (by
    intro y m
    refine ⟨trivial,?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · intro i
      change Fin (x.n+1) at i
      cases i using Fin.cases
      · rfl
      exact pure x (by simp) _
    exact pure y m)
  rw [purePeak,←opt,List.length_cons] at cap
  omega

theorem positive (t : Nat) (h : 0 < t) : 0 < peak t (fun _ : Tree 1 => True) := by
  let x := mono (0 : Fin 1) (NativeBranches.real NativeComb.leaf)
  have ok : TreeLegal t [x] := ⟨h,by simp,trivial⟩
  exact (peakSpec _ _).2 _ ok (fun _ _ => trivial)

#print axioms full
end TreeThree.Plant
