import TreeThree.EPreludeCheck

/-! A common fifteen-move start for the eight chain comparisons.
After the first three moves use only extra leaves, finishing with the
missing pattern itself. In particular the extra 11 arm in WCompare
is unnecessary. -/
namespace TreeThree.EPrelude
open TreeResearch GlobalExchange Small Opening OpeningFour
open OpeningHC (D)

section
variable {n : Nat} (p : Fin n → Fin n)

/-- A path, with all vertices outside the path attached as leaves.
The projection sends each extra leaf to its parent on the path. -/
private def inf (x y : Fin n) := if x = y then x else min (p x) (p y)

private theorem comm (x y : Fin n) : inf p x y = inf p y x := by
  by_cases e : x=y
  · rw [e]
  simp [inf,e,Ne.symm e,min_comm]

variable (fix : ∀ x, p (p x) = p x)
include fix

private theorem stable {x y : Fin n} (h : x ≠ y) : p (inf p x y) = inf p x y := by
  rw [inf,if_neg h]
  rcases min_choice (p x) (p y) with a|a <;> rw [a,fix]

private theorem proj (x y : Fin n) : p (inf p x y) = min (p x) (p y) := by
  by_cases h : x=y
  · simp [inf,h]
  rw [stable p fix h,inf,if_neg h]

private theorem combine (x y z : Fin n) : inf p (inf p x y) z = inf p x (inf p y z) := by
  by_cases all : x=y ∧ y=z
  · simp [inf,all.1,all.2]
  have left : p (inf p (inf p x y) z) = inf p (inf p x y) z := by
    by_cases e : inf p x y = z
    · have ne : x ≠ y := by
        rintro rfl
        exact all ⟨rfl,by simpa [inf] using e⟩
      rw [← e,show inf p (inf p x y) (inf p x y) = inf p x y by simp [inf],stable p fix ne]
    exact stable p fix e
  have right : p (inf p x (inf p y z)) = inf p x (inf p y z) := by
    by_cases e : x = inf p y z
    · have ne : y ≠ z := by
        rintro rfl
        exact all ⟨by simpa [inf] using e,rfl⟩
      rw [e,show inf p (inf p y z) (inf p y z) = inf p y z by simp [inf],stable p fix ne]
    exact stable p fix e
  rw [← left,← right,proj p fix,proj p fix,proj p fix,proj p fix,min_assoc]

private theorem line (x y z : Fin n) (a : inf p x z = x) (b : inf p y z = y) :
    inf p x y = x ∨ inf p y x = y := by
  by_cases ax : x=z
  · exact .inr (by rwa [ax])
  by_cases by' : y=z
  · exact .inl (by rwa [by'])
  by_cases xy : x=y
  · simp [inf,xy]
  have hx := stable p fix ax
  have hy := stable p fix by'
  rw [a] at hx
  rw [b] at hy
  rw [comm p y x,inf,if_neg xy,hx,hy]
  exact min_choice x y
end

/-- The distinguished path has initial green length h, a single zero
and a green tail. The other zero and green leaves share one parent. -/
private structure Shape where
  h : Nat
  tail : Nat
  parent : Nat
  blue : Nat
  green : Nat

private def Shape.len (s : Shape) := s.h + s.tail + 1
private def Shape.n (s : Shape) := s.len + s.blue + s.green
private theorem Shape.pos (s : Shape) : 0 < s.n := by unfold n len; omega

private def Shape.projection (s : Shape) (x : Fin s.n) :=
  if x.val < s.len then x else (⟨s.parent % s.n,Nat.mod_lt _ s.pos⟩ : Fin s.n)

private theorem Shape.fix (s : Shape) (x : Fin s.n) :
    s.projection (s.projection x) = s.projection x := by
  simp only [projection]
  split <;> simp_all

private def Shape.tree (s : Shape) : Bi where
  n := s.n
  nonempty := s.pos
  colour i := if i.val = s.h ∨ s.len ≤ i.val ∧ i.val < s.len + s.blue then 0 else 1
  meet := inf s.projection
  idem := by intro x; simp [inf]
  comm := comm _
  assoc := combine _ s.fix
  ancestorsLinear := line _ s.fix

private structure Row where
  h : Nat
  tail : Nat
  blue : Nat
  bent : Bool
  offset : Nat

/-- Add a green prefix of length d, extend the tail by t, and add
z zero leaves and w green leaves at the same parent. In both bent
patterns the short arm has index one in OpeningFour.four. -/
private def move (r : Row) (d t z w : Nat) : Move :=
  let s : Shape := ⟨d+r.h,r.tail+t,d+r.h-1-r.offset,r.blue+z,w⟩
  let place (i : Nat) :=
    if r.bent then
      if i=0 then d else if i=1 then s.len else d+i-1
    else if i < r.h+r.tail+1 then d+i else d+i+t
  ⟨s.tree,place⟩

private def start (r : Row) : List Move :=
  [move r 0 1 0 0, move r 2 0 0 0, move r 1 0 2 0,
   move r 1 0 1 2, move r 1 0 1 1, move r 1 0 1 0,
   move r 1 0 0 6, move r 1 0 0 5, move r 1 0 0 4, move r 1 0 0 3,
   move r 1 0 0 2, move r 1 0 0 1, move r 1 0 0 0, move r 0 0 0 0]

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem ready {Q : Bi} (m : Q ∈ targets) : Prepared Q := by
  simp only [targets,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked (ms:=start ⟨0,3,0,false,0⟩) rfl (by decide +kernel)
  · exact checked (ms:=start ⟨1,2,0,false,0⟩) rfl (by decide +kernel)
  · exact checked (ms:=start ⟨2,1,0,false,0⟩) rfl (by decide +kernel)
  · exact checked (ms:=start ⟨3,0,0,false,0⟩) rfl (by decide +kernel)
  · exact checked (ms:=start ⟨1,0,2,false,0⟩) rfl (by decide +kernel)
  · exact checked (ms:=start ⟨2,0,1,false,0⟩) rfl (by decide +kernel)
  · exact checked (ms:=start ⟨1,1,1,true,0⟩) rfl (by decide +kernel)
  · exact checked (ms:=start ⟨2,0,1,true,1⟩) rfl (by decide +kernel)

/-- Pay for a replay starting at turn nineteen. -/
theorem extend {Q : Bi} (m : Q ∈ targets) {ys : List Bi}
    (ok : TreeLegal 19 ys)
    (all : ∀ T ∈ ys, after hit D T ∧ ¬ E blocker T ∧ ¬ E Q T) :
    15 + ys.length ≤ score hit D := by
  obtain ⟨xs,len,pre,terms⟩ := ready m
  have tail : TreeLegal (4 + xs.length) ys := by rw [len]; exact ok
  have legal := DecimalExchange.join pre tail (by
    rintro S hs T ht ⟨f⟩
    rcases (terms S hs).2 with ⟨⟨g⟩⟩|⟨⟨g⟩⟩
    · exact (all T ht).2.1 ⟨f.comp g⟩
    exact (all T ht).2.2 ⟨f.comp g⟩)
  have cap := (peakSpec 4 (after hit D)).2 _ legal (by
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · exact (terms T h).1
    exact (all T h).1)
  rw [List.length_append,len] at cap
  exact cap

#print axioms ready
#print axioms extend
end TreeThree.EPrelude
