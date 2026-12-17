import TreeThree.Bound

/-!
Reduce the entire variable-fork comb game to one controlled bad sequence
in a fixed dimension. The last run is incremented before padding with
zeros, so coordinatewise comparison detects the end of the source.
-/

namespace TreeThree.CombUpper
open TreeResearch CombLevels GlobalExchange
open CombReplay (fits)
open CombChart (view)

/-- Every fork of the target can absorb any one step of a binary comb. -/
private theorem enough {xs ys : List Nat} (small : ∀ a ∈ xs, a ≤ 2)
    (room : xs.length ≤ CombReplay.tall ys) : CombFrontier.greedy xs ys = true := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp_all [CombReplay.tall,CombFrontier.greedy]
  | cons b ys ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      rw [CombFrontier.greedy]
      simp only [List.length_cons,CombReplay.tall] at room
      split
      · apply ih (fun t ht => small t (List.mem_cons_of_mem _ ht))
        split at room <;> omega
      · have := small a (by simp)
        apply ih small
        simp only [List.length_cons]
        split at room <;> omega

private theorem spineSize (s : Word) :
    (numeric s).length + forks s + 1 = weight s := by
  have size (xs : List Nat) : (CombReplay.suffix xs).length = xs.length + xs.sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [CombReplay.suffix,CombReplay.ones,ih]; omega
  simp [numeric,CombReplay.word,CombReplay.ones,size,forks,weight]; omega

private theorem narrow {s t : Word} (h : ¬FinalLines.E (tree s) (tree t)) :
    forks t < (numeric s).length := by
  apply Nat.lt_of_not_ge
  intro many
  apply h
  rw [native, ← CombFrontier.greedy_exact]
  apply enough
  · have eq : numeric s = (letters s).map NativeComb.arity := (ChartCore.spineWord ..).symm
    rw [eq]
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    cases b <;> decide
  · simpa only [numeric,CombReplay.word,CombReplay.tallOnes,CombReplay.tallSuffix,forks] using many

private theorem fromView {T : Tree 1} (h : ThreeOrMore T) :
    Represents T (view T) ∧ 3 ≤ forks (view T) := by
  obtain ⟨s,rep,three⟩ := h
  have v := CombChart.viewRep (T:=T) ⟨s,rep⟩
  exact ⟨v,Nat.le_trans three (forkMono (FinalLines.comp rep.2.2 v.2.1))⟩

/-- A first move with three or more forks leaves fewer than u-4 forks
available on every later turn. The same cap includes the first move. -/
theorem forkCap {u : Nat} {xs : List (Tree 1)} (big : 9 ≤ u)
    (ok : TreeLegal u xs) (allow : StandardTree.Permit ThreeOrMore xs) :
    ∀ T ∈ xs, forks (view T) ≤ u-5 := by
  cases xs with
  | nil => simp
  | cons T rest =>
    obtain ⟨a,ha⟩ := fromView (allow T (by simp))
    have size := Nat.le_trans (Nat.le_of_eq a.1.symm) ok.1
    intro U hu
    rcases List.mem_cons.mp hu with rfl|mem
    · unfold weight at size; omega
    · have b := (fromView (allow U (List.mem_cons_of_mem _ mem))).1
      have less : forks (view U) < (numeric (view T)).length :=
        narrow (fun e => ok.2.1 U mem (FinalLines.comp a.2.1 (FinalLines.comp e b.2.2)))
      have := spineSize (view T)
      omega

private def mark (p a : Nat) : List Nat → List Nat
  | [] => (a+1) :: List.replicate p 0
  | b::xs => a :: mark p b xs

private theorem markSize (p a : Nat) (xs : List Nat) :
    (mark p a xs).length = xs.length + p + 1 ∧ (mark p a xs).sum = a + xs.sum + 1 := by
  induction xs generalizing a with
  | nil => simp [mark]
  | cons b xs ih =>
    obtain ⟨len,sum⟩ := ih b
    simp only [mark,List.length_cons,List.sum_cons,len,sum]
    constructor <;> omega

private theorem impossibleZero (p q a : Nat) (xs : List Nat) :
    ¬fits (mark p a xs) (List.replicate q 0) := by
  induction xs generalizing q a with
  | nil => cases q <;> simp [mark,List.replicate_succ,fits]
  | cons b xs ih =>
    cases q with
    | zero => simp [mark,fits]
    | succ q =>
      rw [mark,List.replicate_succ]
      exact fun h => ih q b h.2

private theorem markReflect {p q a b : Nat} {xs ys : List Nat}
    (h : fits (mark p a xs) (mark q b ys)) :
    NativeWQO.Sub (· ≤ ·) (a::xs) (b::ys) := by
  induction xs generalizing a b ys with
  | nil =>
    apply NativeWQO.Sub.take _ (NativeWQO.nilSub ys)
    cases ys <;> simp only [mark,fits] at h <;> omega
  | cons c xs ih =>
    cases ys with
    | nil => exact False.elim (impossibleZero p q c xs h.2)
    | cons d ys => exact .take h.1 (ih h.2)

private noncomputable def vector (u : Nat) (T : Tree 1) :=
  mark (u-5-forks (view T)) (view T).initial (view T).runs

private theorem reduce {u d : Nat} {xs : List (Tree 1)}
    (allow : StandardTree.Permit ThreeOrMore xs) (ok : TreeLegal (d+6) xs) :
    Legal fits List.sum d (xs.map (vector u)) := by
  induction xs generalizing d with
  | nil => trivial
  | cons T xs ih =>
    obtain ⟨a,ha⟩ := fromView (allow T (by simp))
    refine ⟨?_,?_,?_⟩
    · unfold vector
      rw [(markSize ..).2]
      have size := Nat.le_trans (Nat.le_of_eq a.1.symm) ok.1
      unfold weight at size; omega
    · intro v hv cmp
      obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hv
      have b := (fromView (allow U (List.mem_cons_of_mem _ hu))).1
      apply ok.2.1 U hu
      apply FinalLines.comp a.2.1
      exact FinalLines.comp (subRuns (markReflect cmp)) b.2.2
    · exact ih (d:=d+1) (fun U hu => allow U (List.mem_cons_of_mem _ hu)) ok.2.2

theorem bound (sharp : ∀ (m n : Nat) (xs : List (List Nat)),
    (∀ x ∈ xs, x.length = m) → TreeResearch.Legal CombReplay.fits List.sum (n+1) xs →
    n+1+xs.length ≤ TreeThree.Bound.ack (m+1) n)
    (u : Nat) (big : 9 ≤ u) :
    u + GlobalExchange.peak u CombLevels.ThreeOrMore ≤ 6 + TreeThree.Bound.ack (u-3) (u-7) := by
  obtain ⟨xs,ok,allow,len⟩ := (peakSpec u ThreeOrMore).1
  have cap := forkCap big ok allow
  have dim : ∀ x ∈ xs.map (vector u), x.length = u-4 := by
    intro x hx
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hx
    have small := cap T hT
    unfold vector
    rw [(markSize ..).1]
    unfold forks at *
    omega
  have good := reduce (u:=u) (d:=u-7+1) allow (by rw [show u-7+1+6=u by omega]; exact ok)
  have estimate := sharp (u-4) (u-7) _ dim good
  rw [List.length_map,len,show u-4+1=u-3 by omega] at estimate
  omega

#print axioms bound
end TreeThree.CombUpper
