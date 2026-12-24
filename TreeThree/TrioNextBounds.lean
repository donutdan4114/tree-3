import TreeThree.TrioNextGrid

/-! Quantitative restrictions on surviving large triples. -/
namespace TreeThree.TrioNext
open TreeResearch GlobalExchange
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three pair triple)
open Profile (Present)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail ys : List Trio} {t b k n j r : Nat} {P : Trio → Prop}


theorem someTall (h : j ≤ cost x) : Tall (j / 3) x := by
  by_contra no
  have a := notTall no 0
  have c := notTall no 1
  have d := notTall no 2
  unfold cost at h
  omega

theorem narrowTall (h : j ≤ cost x) (big : 9*k+5 < j) (no : ¬Wide (3*k+2) x) :
    Tall (k + (j - (7*k+3)) + 1) x := by
  obtain ⟨i,cap⟩ := someTall h
  have small (l) (ne : i ≠ l) : (x l).n ≤ 3*k+1 :=
    Nat.le_of_not_gt (fun q => no ⟨i,l,ne,by omega,q⟩)
  have a := small 0
  have c := small 1
  have d := small 2
  refine ⟨i,?_⟩
  unfold cost at h
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> omega

theorem rectangleBound (pr : Prunable P b) (opt : Opt t P (pre++tail))
    (h : Live P pre x) (w : Wide (k+2) x) (size : j ≤ cost x)
    (use : j ≤ t+pre.length ∨ x ∈ tail) :
    k*j ≤ tail.length + k*(9*k+5) := by
  by_cases small : j ≤ 9*k+5
  · exact (Nat.mul_le_mul_left k small).trans (Nat.le_add_left ..)
  by_cases zero : k=0
  · simp [zero]
  by_cases wide : Wide (3*k+2) x
  · let n := j/3 - (3*k+1)
    have big : Tall (3*k+n+1) x := by
      rw [show 3*k+n+1=j/3 by omega]
      exact someTall size
    have a := rectangle pr opt h wide big (use.imp_left (fun _ => by omega))
    rw [Nat.mul_comm 3 k,Nat.mul_assoc] at a
    calc
      k*j ≤ k*(3*n + (9*k+5)) := Nat.mul_le_mul_left k (by omega)
      _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add_right a _
  have a := rectangle pr opt h w (n:=j-(7*k+3)) (narrowTall size (by omega) wide) (use.imp_left (fun _ => by omega))
  calc
    k*j ≤ k*((j-(7*k+3)) + (9*k+5)) := Nat.mul_le_mul_left k (by omega)
    _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add_right a _

/-- The second-largest branch shrinks the global cost ceiling.
For k=2, a move with two branches of size at least four has
3·cost ≤ N+t+46, versus 2·cost ≤ N+t+b−1 for arbitrary moves. -/
theorem wideCap (pr : Prunable P b) (opt : Opt t P xs) (mem : x ∈ xs)
    (w : Wide (k+2) x) :
    (k+1)*cost x ≤ t + xs.length + k*(9*k+5) := by
  obtain ⟨pre,tail,rfl⟩ := List.mem_iff_append.mp mem
  have l := rectangleBound pr opt (opt.suffix.2.1 x (.head _)) w le_rfl (.inr (.head _))
  have := opt.suffix.1.1
  rw [Nat.add_mul,one_mul,List.length_append]
  omega

/-- A stopping rule for the game restricted to large second components.
It holds for every optimal prefix past the stated bound. -/
def Paid (k t : Nat) (P : Trio → Prop) (pre : List Trio) :=
  ∀ x, Live P pre x → Wide (k+2) x → cost x < t + pre.length

theorem paid (pr : Prunable P b) (opt : Opt t P (pre++tail))
    (clock : tail.length + k*(9*k+5) < k*(t+pre.length)) : Paid k t P pre := by
  intro x m w
  exact Nat.lt_of_not_ge (fun e => Nat.not_le_of_gt clock (rectangleBound pr opt m w e (.inl le_rfl)))

theorem third (pr : Prunable P b) (opt : Opt t P (pre++tail))
    (clock : (pre++tail).length + 46 < 2*t + 3*pre.length) : Paid 2 t P pre := by
  apply paid pr opt
  rw [List.length_append] at clock
  omega

#print axioms rectangleBound
#print axioms wideCap
#print axioms paid
#print axioms third
end TreeThree.TrioNext
