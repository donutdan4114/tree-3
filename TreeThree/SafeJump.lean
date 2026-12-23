import TreeThree.SafeRamp
import TreeThree.SafeMark

/-! A Safe game can index many independent Low games. Each of those
games is long enough to make the next Low game much larger. -/
namespace TreeThree.SafeGrowth
open TreeResearch GlobalExchange Small SafeMark GoucherRuns
open DGoal (Safe)
open MarkerGrowth (iterate)

private theorem markRun {T : Bi} (a : Safe T) {xs : List Bi} {s k : Nat}
    (ok : TreeLegal s xs) (low : ∀ A ∈ xs, Low A) (fit : T.n + s + 8 ≤ k) :
    TreeLegal k (xs.map (box T)) := by
  induction xs generalizing s k with
  | nil => trivial
  | cons A xs ih =>
    have h := low A (.head _)
    refine ⟨?_,?_,ih ok.2.2 (fun _ m => low _ (.tail _ m)) (by omega)⟩
    · rw [fee a h]
      have := ok.1
      omega
    intro Y m e
    obtain ⟨Z,mZ,rfl⟩ := List.mem_map.mp m
    exact ok.2.1 Z mZ ((order a a h (low _ (.tail _ mZ)) e).2 rfl)

theorem blocks {n : Nat} (lo : 20 ≤ n) (base : n ≤ peak 8 Low)
    {xs : List Bi} {t k x : Nat} (leg : TreeLegal t xs) (safe : ∀ X ∈ xs, Safe X)
    (fits : t + 19 + 3*x ≤ k) :
    ∃ ys, TreeLegal k ys ∧ (xs ≠ [] → iterate (pay n) xs.length x ≤ ys.length) ∧
      ∀ Y ∈ ys, ∃ X ∈ xs, ∃ A, Low A ∧ Y = box X A := by
  induction xs generalizing t k x with
  | nil => exact ⟨[],trivial,by simp,by simp⟩
  | cons T xs ih =>
    have a := safe T (.head _)
    obtain ⟨us,ok,low,len⟩ := (peakSpec (8+3*(x+1)) Low).1
    let front := us.map (box T)
    have play : TreeLegal k front := markRun a ok low (by have := leg.1; omega)
    have size : 3*pay n x+1 ≤ front.length := by
      rw [show front.length = _ from (List.length_map _).trans len]
      exact paid lo base x
    obtain ⟨ys,h,more,tr⟩ := ih (k:=k+front.length) (x:=pay n x) leg.2.2
      (fun _ m => safe _ (.tail _ m)) (by omega)
    have joined := DecimalExchange.join play h (by
      intro X m Y r cmp
      obtain ⟨A,j,rfl⟩ := List.mem_map.mp m
      obtain ⟨V,v,B,b,rfl⟩ := tr Y r
      exact leg.2.1 V v (order a (safe V (.tail _ v)) (low _ j) b cmp).1)
    refine ⟨front++ys,joined,?_,?_⟩
    · intro _
      rw [List.length_cons,iterate,List.length_append]
      by_cases e : xs = []
      · rw [e,List.length_nil,iterate]; omega
      have := more e
      omega
    intro Y r
    rcases List.mem_append.mp r with m|m
    · obtain ⟨S,j,rfl⟩ := List.mem_map.mp m
      exact ⟨T,.head _,S,low _ j,rfl⟩
    obtain ⟨V,v,g⟩ := tr Y m
    exact ⟨V,.tail _ v,g⟩

theorem upPay {n : Nat} (lo : 20 ≤ n) (x : Nat) : x < pay n x := by
  have := pays lo x
  omega

theorem jumpStep {n : Nat} (lo : 20 ≤ n) (base : n ≤ peak 8 Low)
    {t m : Nat} (h : m ≤ peak t Safe) :
    jump n m ≤ peak (t+19) Safe := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec t Safe).1
  obtain ⟨ys,play,more,tr⟩ := blocks lo base (k:=t+19) (x:=0) ok all (by omega)
  have hi := (peakSpec (t+19) Safe).2 ys play (by
    intro Y r
    obtain ⟨T,v,U,b,rfl⟩ := tr Y r
    exact good (all T v) b)
  by_cases e : xs = []
  · rw [e,List.length_nil] at len
    rw [show m=0 by omega]
    exact Nat.zero_le _
  exact (iterSteps (upPay lo) (h.trans len.ge)).trans ((more e).trans hi)

theorem jumps {n : Nat} (lo : 20 ≤ n) (base : n ≤ peak 8 Low)
    {t m : Nat} (h : m ≤ peak t Safe) (d : Nat) :
    iterate (jump n) d m ≤ peak (t+19*d) Safe := by
  induction d generalizing t m with
  | zero => exact h
  | succ d ih =>
    rw [iterate,show t+19*(d+1) = t+19+19*d by omega]
    exact ih (jumpStep lo base h)

theorem start {n : Nat} (h : n ≤ peak 8 Low) : n ≤ peak 8 Safe := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 8 Low).1
  exact h.trans (len.ge.trans ((peakSpec 8 Safe).2 xs ok (fun X m => (all X m).1)))

#print axioms blocks
#print axioms jumpStep
#print axioms jumps
end TreeThree.SafeGrowth
