import TreeThree.GuardPair

/-! A guard in both growing arms forces the third arm to compare
only with the corresponding tag. Each row admits an arbitrary Pair play. -/
noncomputable section
namespace TreeThree.GuardTriple
open TreeResearch GlobalExchange
open ProfileTrees (E)
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three pair triple)
open GoucherRuns (weak weakGrow)
open MarkerGrowth (iterate)
open GuardPair (fork forkSize left cancel down pad padSize big)
variable {x y : Trio} {xs ys : List Trio} {t k r s : Nat} {A T U : Tree 1}

def move (A T : Tree 1) (x : Trio) : Trio :=
  fun j => if (x j).n=1 then pad T else fork A (x j)

theorem allow (A T x) : Three (move A T x) := by
  intro i
  unfold move
  split
  · exact big _
  exact GuardPair.forkBig _ _

theorem price (p : Pair x) (A T : Tree 1) :
    cost (move A T x) = cost x + T.n + 2*A.n + 3 := by
  obtain ⟨i,a,c⟩ := p
  have f (j) (h : j ≠ i) : (x j).n ≠ 1 := by have := c j h; omega
  unfold cost move
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · simp only [a,if_true,if_neg (f 1 (by decide)),if_neg (f 2 (by decide)),padSize,forkSize]
    omega
  · simp only [a,if_true,if_neg (f 0 (by decide)),if_neg (f 2 (by decide)),padSize,forkSize]
    omega
  simp only [a,if_true,if_neg (f 0 (by decide)),if_neg (f 1 (by decide)),padSize,forkSize]
  omega


/-- The tag need only exclude every fork after padding. -/
def Barrier (A T : Tree 1) : Prop := ∀ V, ¬ E (fork A V) (pad T)

theorem reflectBarrier (p : Pair x) (q : Pair y) (avoid : Barrier A U)
    (e : Match (move A T x) (move A U y)) : E T U ∧ Match x y := by
  obtain ⟨i,a,c⟩ := p
  obtain ⟨j,b,d⟩ := q
  obtain ⟨f,inj,h⟩ := e
  have align : f i = j := by
    obtain ⟨l,rfl⟩ := Finite.surjective_of_injective inj j
    by_contra ne
    have z := c l (by rintro rfl; contradiction)
    have v := h l
    simp only [move,if_neg (by omega : (x l).n ≠ 1),b,if_true] at v
    exact avoid _ v
  have g := h i
  simp only [move,a,align,b,if_true] at g
  refine ⟨down (down g),f,inj,?_⟩
  intro l
  by_cases eq : l=i
  · subst l
    exact ProfileTrees.law.trans (RayShape.one a) (RayShape.tipIn _)
  have ne : f l ≠ j := fun w => eq (inj (w.trans align.symm))
  have v := h l
  have := c l eq
  have := d (f l) ne
  simp only [move,if_neg (by omega : (x l).n ≠ 1),if_neg (by omega : (y (f l)).n ≠ 1)] at v
  exact cancel v

theorem playBarrier (p : Play k xs) (a : ∀ x ∈ xs, Pair x) (avoid : Barrier A T)
    (fit : k+T.n+2*A.n+3 ≤ t) : Play t (xs.map (move A T)) := by
  induction xs generalizing t k with
  | nil => trivial
  | cons x xs ih =>
    rw [List.forall_mem_cons] at a
    refine ⟨?_,?_,ih p.2.2 a.2 (by omega)⟩
    · change cost (move A T x) ≤ t
      rw [price a.1]
      have := p.1
      omega
    intro y m e
    obtain ⟨z,u,rfl⟩ := List.mem_map.mp m
    exact p.2.1 _ u (reflectBarrier a.1 (a.2 z u) avoid e).2

theorem reflect (p : Pair x) (q : Pair y) (avoid : GuardPair.Safe A U)
    (e : Match (move A T x) (move A U y)) : E T U ∧ Match x y :=
  reflectBarrier p q (fun _ => GuardPair.reject avoid) e

theorem play (p : Play k xs) (a : ∀ x ∈ xs, Pair x) (avoid : GuardPair.Safe A T)
    (fit : k+T.n+2*A.n+3 ≤ t) : Play t (xs.map (move A T)) :=
  playBarrier p a (fun _ => GuardPair.reject avoid) fit

#print axioms reflect
#print axioms play
end TreeThree.GuardTriple
end
