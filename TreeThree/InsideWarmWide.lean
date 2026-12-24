import TreeThree.InsideBase

/-! Two designated nonleaf children. A degree-(n+2) source root
must align when every target child misses that degree. -/
noncomputable section
namespace TreeThree.InsideWarm
open TreeResearch GlobalExchange Inside
open ProfileTrees (E)
open RayShape (node project align tip tipSize tipIn edge chain chainSize bush bushSize)
open StarWarm (A B arms smallNo noSmall leaves)
open StrictSeeds (spike triple threeSons)
open PairStart (Big row)
open OneSpare (two)
variable {n : Nat} {T V C D : Tree 1}

def sides (n : Nat) (T V : Tree 1) : Fin (n+2) → Tree 1 :=
  Fin.cons T (arms n V)

def wide (n : Nat) (T V : Tree 1) := node (sides n T V)

theorem wideSize (n T V) : (wide n T V).n = n+1+T.n+V.n := by
  simp [wide,sides,arms,RayShape.total,Fin.sum_univ_succ]
  omega

theorem slots {i : Fin (n+2)} (a : 2 ≤ (sides n T V i).n) :
    i = 0 ∨ i = Fin.succ 0 := by
  cases i using Fin.cases with
  | zero => exact .inl rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => exact .inr rfl
    | succ j =>
      change 2 ≤ tip.n at a
      rw [tipSize] at a
      omega

theorem deny (u : ¬ E (A (n+1)) T) (v : ¬ E (A (n+1)) V)
    (i : Fin (n+2)) : ¬ E (A (n+1)) (sides n T V i) := by
  cases i using Fin.cases with
  | zero => exact u
  | succ j =>
    cases j using Fin.cases with
    | zero => exact v
    | succ _ => exact fun h => u (ProfileTrees.law.trans h (tipIn _))

theorem alignOnly {f : Fin (n+2) → Tree 1}
    (u : ¬ E (A (n+1)) T) (v : ¬ E (A (n+1)) V)
    (e : E (node f) (wide n T V)) :
    ∃ p : Fin (n+2) → Fin (n+2), Function.Injective p ∧
      ∀ i, E (f i) (sides n T V (p i)) := by
  rcases project e with ⟨p,h,l⟩|⟨j,h⟩
  · exact ⟨p,h,l⟩
  exact (deny u v j (ProfileTrees.law.trans (RayShape.anyBush f le_rfl) h)).elim

theorem recovery (a : 2 ≤ C.n) (b : 2 ≤ D.n)
    (u : ¬ E (A (n+1)) T) (v : ¬ E (A (n+1)) V)
    (e : E (wide n C D) (wide n T V)) :
    (E C T ∧ E D V) ∨ (E C V ∧ E D T) := by
  obtain ⟨p,inj,h⟩ := alignOnly u v e
  have first : E C (sides n T V (p 0)) := h 0
  have next : E D (sides n T V (p (Fin.succ 0))) := h (Fin.succ 0)
  have ne : p (Fin.succ 0) ≠ p 0 := inj.ne (Fin.succ_ne_zero _)
  rcases slots (a.trans (ProfileTrees.mono first)) with l|l <;>
    rcases slots (b.trans (ProfileTrees.mono next)) with r|r
  · exact (ne (r.trans l.symm)).elim
  · rw [l] at first
    rw [r] at next
    exact .inl ⟨first,next⟩
  · rw [l] at first
    rw [r] at next
    exact .inr ⟨first,next⟩
  exact (ne (r.trans l.symm)).elim

theorem noTriple (u : ¬ E (A (n+2)) T) (v : ¬ E (A (n+2)) V) :
    ¬ E (triple n) (wide (n+1) T V) := by
  intro e
  obtain ⟨p,inj,h⟩ := alignOnly u v e
  have l (i) (a : E (chain 1) (sides (n+1) T V (p i))) :
      p i = 0 ∨ p i = Fin.succ 0 := slots ((chainSize 1).ge.trans (ProfileTrees.mono a))
  let j : Fin (n+3) := Fin.succ 0
  let k : Fin (n+3) := Fin.succ (Fin.succ 0)
  have a := inj.ne (show (0 : Fin (n+3)) ≠ j by simp [j])
  have b := inj.ne (show (0 : Fin (n+3)) ≠ k from Ne.symm (Fin.succ_ne_zero _))
  have c := inj.ne (show j ≠ k from (Fin.succ_injective _).ne (Ne.symm (Fin.succ_ne_zero _)))
  rcases l 0 (h 0) with x|x <;> rcases l j (h j) with y|y <;>
    rcases l k (h k) with z|z <;>
    first | exact a (x.trans y.symm) | exact b (x.trans z.symm) | exact c (y.trans z.symm)

theorem markedWide (n : Nat) (a : 2 ≤ T.n) (b : 2 ≤ V.n) :
    E (spike n) (wide n T V) := by
  apply align id Function.injective_id
  intro i
  cases i using Fin.cases with
  | zero => exact edge a
  | succ j =>
    cases j using Fin.cases with
    | zero => exact edge b
    | succ _ => exact tipIn _

theorem wideBig (hn : 5 ≤ n) (a : 2 ≤ T.n) (b : 2 ≤ V.n)
    (u : ¬ E (A (n+1)) T) (v : ¬ E (A (n+1)) V) :
    Big (n+1) (wide n T V) := by
  refine ⟨⟨ProfileTrees.law.trans (StrictSeeds.valid hn 0).1.1 (markedWide n a b),?_⟩,
    by rw [wideSize]; omega⟩
  intro e
  obtain ⟨j,h⟩ := Inside.down (by omega : n+2 < n+3) e
  exact deny u v j (ProfileTrees.law.trans (StarWarm.more (by omega : n+2 ≤ n+3)) h)

#print axioms wideSize
#print axioms slots
#print axioms deny
#print axioms alignOnly
#print axioms recovery
#print axioms noTriple
#print axioms markedWide
#print axioms wideBig
end TreeThree.InsideWarm
end
