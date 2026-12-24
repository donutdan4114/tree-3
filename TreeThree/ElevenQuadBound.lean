import TreeThree.SortedPairs
import Mathlib.Data.Fin.Tuple.Sort

/-! Four nonincreasing nonnegative coordinates with initial total three.
The first partition leaves two rows, two columns or a single row or
column. Each case is controlled by the sorted-pair theorem. -/
namespace TreeThree.Eleven
open TreeResearch
open Sorted (Pair lePair sorted weight)

structure Partition where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  order : d ≤ c ∧ c ≤ b ∧ b ≤ a

namespace Partition

def mass (x : Partition) := x.a + x.b + x.c + x.d

def below (x y : Partition) := x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ x.d ≤ y.d

def rows (x : Partition) : Pair := (x.b,x.a)

def level (x : Partition) (n : Nat) :=
  if n ≤ x.d then 4 else if n ≤ x.c then 3 else if n ≤ x.b then 2 else if n ≤ x.a then 1 else 0

def columns (x : Partition) : Pair := (x.level 2,x.level 1)

/-- A column of heights 2, 3 or 4 gets the pairs (1,1), (1,2)
or (2,2). A pure row gets one extra unit on the second coordinate. -/
def axis (x : Partition) : Pair :=
  if x.b = 0 then (0,x.a+1) else (1+x.d,1+x.c)

variable {x y : Partition} {xs : List Partition} {t : Nat}

private theorem thresholds (x : Partition) (n : Nat) :
    (n ≤ x.a ↔ 1 ≤ x.level n) ∧ (n ≤ x.b ↔ 2 ≤ x.level n) ∧
    (n ≤ x.c ↔ 3 ≤ x.level n) ∧ (n ≤ x.d ↔ 4 ≤ x.level n) := by
  have := x.order
  unfold level
  repeat' first | split | omega

private theorem dual (a : x.a ≤ 2) (_b : y.a ≤ 2) (le : lePair x.columns y.columns) :
    below x y := by
  have o := x.order
  have t (n : Nat) (h : n=1 ∨ n=2) :
      (n ≤ x.a → n ≤ y.a) ∧ (n ≤ x.b → n ≤ y.b) ∧
      (n ≤ x.c → n ≤ y.c) ∧ (n ≤ x.d → n ≤ y.d) := by
    have q : x.level n ≤ y.level n := h.elim (fun e => e.symm ▸ le.2) (fun e => e.symm ▸ le.1)
    obtain ⟨u,v,w,z⟩ := thresholds x n
    obtain ⟨U,V,W,Z⟩ := thresholds y n
    exact ⟨fun g => U.mpr ((u.mp g).trans q),fun g => V.mpr ((v.mp g).trans q),
      fun g => W.mpr ((w.mp g).trans q),fun g => Z.mpr ((z.mp g).trans q)⟩
  obtain ⟨a₁,b₁,c₁,d₁⟩ := t 1 (.inl rfl)
  obtain ⟨a₂,b₂,c₂,d₂⟩ := t 2 (.inr rfl)
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem run (p : Partition → Prop) (map : Partition → Pair)
    (price : ∀ x, p x → weight (map x) ≤ x.mass+1)
    (mono : ∀ x y, p x → p y → lePair (map x) (map y) → below x y)
    (ok : Legal below mass t xs) (all : ∀ x ∈ xs, p x) :
    Legal lePair weight (t+1) (xs.map map) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨(price _ (all _ (.head _))).trans (Nat.add_le_add_right ok.1 _),?_,
      ih ok.2.2 (fun y h => all _ (.tail _ h))⟩
    intro z m cmp
    obtain ⟨y,g,rfl⟩ := List.mem_map.mp m
    exact ok.2.1 _ g (mono _ _ (all _ (.head _)) (all _ (.tail _ g)) cmp)

private theorem tail (p : Partition → Prop) (map : Partition → Pair)
    (price : ∀ x, p x → weight (map x) ≤ x.mass+1 ∧ sorted (map x))
    (mono : ∀ x y, p x → p y → lePair (map x) (map y) → below x y)
    (ok : Legal below mass 4 xs) (all : ∀ x ∈ xs, p x) :
    xs.length ≤ 22 := by
  have order : ∀ y ∈ xs.map map, sorted y := by
    intro y h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    exact (price _ (all x m)).2
  have h := Sorted.pairUpper ⟨run p map (fun x a => (price x a).1) mono ok all,order⟩
  rw [List.length_map,show Sorted.F (4+1)=28 from rfl] at h
  omega

theorem bound (ok : Legal below mass 3 xs) : xs.length ≤ 23 := by
  cases xs with
  | nil => decide
  | cons x xs =>
    suffices xs.length ≤ 22 by simpa using this
    have low := ok.1
    unfold mass at low
    obtain ⟨_,_,_⟩ := x.order
    by_cases few : x.a ≤ 1
    · refine tail (fun y => y.c=0) rows ?_ ?_ ok.2.2 ?_
      · intro y h
        have := y.order
        unfold weight sorted rows mass
        omega
      · intro y z a b le
        have := y.order
        simp only [lePair,rows] at le
        unfold below
        omega
      intro y m
      have no := ok.2.1 _ m
      have := y.order
      unfold below at no
      omega
    by_cases high : 3 ≤ x.a
    · refine tail (fun y => y.a≤2) columns ?_ (fun _ _ => dual) ok.2.2 ?_
      · intro y h
        have := y.order
        simp only [weight,sorted,columns,mass,level]
        repeat' first | split | omega
      intro y m
      have no := ok.2.1 _ m
      unfold below at no
      omega
    refine tail (fun y => y.a≤1 ∨ y.b=0) axis ?_ ?_ ok.2.2 ?_
    · intro y h
      have := y.order
      unfold axis
      split <;> simp only [weight,sorted,mass] <;> omega
    · intro y z a b le
      have c := y.order
      have d := z.order
      unfold axis at le
      unfold below
      split at le <;> split at le <;> simp only [lePair] at le <;> omega
    intro y m
    have no := ok.2.1 _ m
    unfold below at no
    omega

#print axioms bound
end Partition
end TreeThree.Eleven
