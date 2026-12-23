import TreeThree.SafePair
import TreeThree.DTwo

/-! Three extra vertices suffice to replace each move in a common
continuation by an entire one-colour game. The result is itself
a common continuation, so the operation can be repeated. -/
namespace TreeThree.SafeGrowth
open TreeResearch GlobalExchange Small GoucherRuns SafePair
open DGoal (Safe F L)
open MarkerGrowth (iterate)

private theorem run {T : Bi} (a : Safe T) {xs : List (Tree 1)} {s k : Nat}
    (ok : TreeLegal s xs) (fit : T.n + 1 + s ≤ k) :
    TreeLegal k (xs.map (wrap T)) := by
  induction xs generalizing s k with
  | nil => trivial
  | cons X xs ih =>
    refine ⟨?_,?_,ih ok.2.2 (by omega)⟩
    · rw [budget a]
      have := ok.1
      omega
    intro Y m e
    obtain ⟨Z,mZ,rfl⟩ := List.mem_map.mp m
    exact ok.2.1 Z mZ ((order a a e).2 rfl)

theorem replay {xs : List Bi} {t k x : Nat} (leg : TreeLegal t xs)
    (safe : ∀ X∈xs, Safe X) (seed : 1 ≤ x) (fits : t + x + 2 ≤ k) :
    ∃ ys, TreeLegal k ys ∧ (xs ≠ [] → iterate weak xs.length x ≤ ys.length) ∧
      ∀ Y ∈ ys, ∃ T ∈ xs, ∃ U, Y = wrap T U := by
  induction xs generalizing t k x with
  | nil => exact ⟨[],trivial,by simp,by simp⟩
  | cons T xs ih =>
    have a := safe T (.head _)
    obtain ⟨us,ok,_,len⟩ := (peakSpec (x+1) (fun _ : Tree 1 => True)).1
    let front := us.map (wrap T)
    have play : TreeLegal k front := run a ok (by have := leg.1; omega)
    have size : front.length = weak x := (List.length_map _).trans len
    obtain ⟨ys,h,lo,tr⟩ := ih (k:=k+front.length) (x:=weak x) leg.2.2
      (fun _ m => safe _ (.tail _ m)) (by have := weakGrow x; omega) (by omega)
    have joined := DecimalExchange.join play h (by
      intro X m Y n cmp
      obtain ⟨S,r,rfl⟩ := List.mem_map.mp m
      obtain ⟨V,v,U,rfl⟩ := tr Y n
      exact leg.2.1 V v (order a (safe V (.tail _ v)) cmp).1)
    refine ⟨front++ys,joined,?_,?_⟩
    · intro _
      rw [List.length_cons,iterate,List.length_append,size]
      by_cases e : xs = []
      · rw [e,List.length_nil,iterate]; omega
      have := lo e
      omega
    intro Y n
    rcases List.mem_append.mp n with m|m
    · obtain ⟨S,_,rfl⟩ := List.mem_map.mp m
      exact ⟨T,.head _,S,rfl⟩
    obtain ⟨V,v,g⟩ := tr Y m
    exact ⟨V,.tail _ v,g⟩

noncomputable def gain (n : Nat) := iterate weak n 1

theorem rise (n : Nat) : n < gain n := by
  have := iterGrow weak weakGrow n 1
  unfold gain
  omega

theorem strict {m n} (h : m < n) : gain m < gain n := by
  suffices all : ∀ x, iterate weak m x < iterate weak n x from all 1
  intro x
  induction m generalizing n x with
  | zero =>
    rw [iterate]
    have := iterGrow weak weakGrow n x
    omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => rw [iterate,iterate]; exact ih (by omega) _

theorem step {n t : Nat} (pos : 0 < n) (h : n ≤ peak t Safe) :
    gain n ≤ peak (t+3) Safe := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec t Safe).1
  obtain ⟨ys,play,more,tr⟩ := replay (k:=t+3) (x:=1) ok all (by decide) (by omega)
  have hi := (peakSpec (t+3) Safe).2 ys play (by
    intro Y m
    obtain ⟨T,v,U,rfl⟩ := tr Y m
    exact good (represent (all T v)) _)
  have enough : gain xs.length ≤ ys.length := more (by intro e; rw [e] at len; simp at len; omega)
  rcases Nat.eq_or_lt_of_le (show n ≤ xs.length by omega) with e|lt
  · rw [e]; exact enough.trans hi
  exact (strict lt).le.trans (enough.trans hi)

theorem repeatGain {n t : Nat} (pos : 0 < n) (h : n ≤ peak t Safe) (d : Nat) :
    iterate gain d n ≤ peak (t+3*d) Safe := by
  induction d generalizing n t with
  | zero => exact h
  | succ d ih =>
    rw [iterate,show t+3*(d+1) = t+3+3*d by omega]
    exact ih (pos.trans (rise n)) (step pos h)

def times := 2863311528

theorem both {n : Nat} (pos : 0 < n) (h : n ≤ peak 8 Safe) :
    8589934589 + iterate gain times n ≤ min (DFour.residual F) (DFour.residual L) := by
  have lower := repeatGain pos h times
  have pad := FundingTail.peakMono Safe (by decide : 8+3*times ≤ 8589934594)
  exact (Nat.add_le_add_left (lower.trans pad) _).trans T5.both

#print axioms replay
#print axioms step
#print axioms repeatGain
#print axioms both
end TreeThree.SafeGrowth
