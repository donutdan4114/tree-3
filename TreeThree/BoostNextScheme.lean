import TreeThree.BoostNextMath

/-! Replace each source move by a block from an independent game.
The next source move costs one more turn, so a block must cover
that turn as well as the change in its side allowance. -/
namespace TreeThree.BoostNext
open TreeResearch GlobalExchange Small
open MarkerGrowth (iterate)

structure Scheme (P S : Bi → Prop) (f : Bi → Bi → Bi) (tax : Nat)
    (toll raise : Nat → Nat) : Prop where
  size : ∀ {T A}, P T → S A → (f T A).n = T.n+A.n+tax
  safe : ∀ {T A}, P T → S A → P (f T A)
  order : ∀ {T U A B}, P T → P U → S A → S B → E (f T A) (f U B) → E T U ∧ (T=U → E A B)
  enough : ∀ x, raise x ≤ peak (toll x) S ∧ toll (raise x)+1 ≤ toll x + peak (toll x) S

namespace Scheme
variable {x k t m tax : Nat} {P S : Bi → Prop} {f : Bi → Bi → Bi} {toll raise : Nat → Nat}
  (s : Scheme P S f tax toll raise)

include s

private theorem markRun {T : Bi} (a : P T) {xs : List Bi} {r : Nat}
    (ok : TreeLegal r xs) (low : ∀ A ∈ xs, S A) (fit : T.n + r + tax ≤ k) :
    TreeLegal k (xs.map (f T)) := by
  induction xs generalizing r k with
  | nil => trivial
  | cons A xs ih =>
    have ah := low A (.head _)
    refine ⟨?_,?_,ih ok.2.2 (fun _ m => low _ (.tail _ m)) (by omega)⟩
    · rw [s.size a ah]
      have := ok.1
      omega
    intro Y m e
    obtain ⟨Z,mZ,rfl⟩ := List.mem_map.mp m
    exact ok.2.1 Z mZ ((s.order a a ah (low _ (.tail _ mZ)) e).2 rfl)

theorem blocks {xs : List Bi}
    (leg : TreeLegal t xs) (all : ∀ X ∈ xs, P X)
    (fits : t + tax + toll x ≤ k) :
    ∃ ys, TreeLegal k ys ∧ (xs ≠ [] → iterate (raise) xs.length x ≤ ys.length) ∧
      ∀ Y ∈ ys, P Y ∧ ∃ X ∈ xs, ∃ A, S A ∧ Y = f X A := by
  induction xs generalizing t k x with
  | nil => exact ⟨[],trivial,by simp,by simp⟩
  | cons T xs ih =>
    have a := all T (.head _)
    obtain ⟨us,ok,low,len⟩ := (peakSpec (toll x) (S)).1
    let front := us.map (f T)
    have play : TreeLegal k front := markRun s a ok low (by
      have := leg.1
      omega)
    have bill := s.enough x
    have eq : front.length = peak (toll x) S := (List.length_map _).trans len
    rw [← eq] at bill
    obtain ⟨ys,ok',more,tr⟩ := ih (k:=k+front.length) (x:=raise x) leg.2.2
      (fun _ m => all _ (.tail _ m)) (by omega)
    have joined := DecimalExchange.join play ok' (by
      intro X m Y r cmp
      obtain ⟨A,j,rfl⟩ := List.mem_map.mp m
      obtain ⟨_,V,v,B,b,rfl⟩ := tr Y r
      exact leg.2.1 V v (s.order a (all V (.tail _ v)) (low _ j) b cmp).1)
    refine ⟨front++ys,joined,?_,?_⟩
    · intro _
      rw [List.length_cons,iterate,List.length_append]
      by_cases e : xs = []
      · rw [e,List.length_nil,iterate]; omega
      have := more e
      omega
    intro Y r
    rcases List.mem_append.mp r with m|m
    · obtain ⟨A,j,rfl⟩ := List.mem_map.mp m
      exact ⟨s.safe a (low A j),T,.head _,A,low A j,rfl⟩
    obtain ⟨valid,V,v,g⟩ := tr Y m
    exact ⟨valid,V,.tail _ v,g⟩

theorem step (up : ∀ x, x < raise x) (pos : 0 < m) (has : m ≤ peak t P) :
    iterate raise m 0 ≤ peak (t+tax+toll 0) P := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec t P).1
  obtain ⟨ys,play,more,tr⟩ := s.blocks (x:=0) ok all (Nat.le_refl _)
  have hi := (peakSpec (t+tax+toll 0) P).2 ys play (fun Y r => (tr Y r).1)
  have posxs : xs ≠ [] := by intro e; rw [e,List.length_nil] at len; omega
  exact (SafeGrowth.iterSteps up (has.trans len.ge)).trans ((more posxs).trans hi)

#print axioms blocks
#print axioms step
end Scheme
end TreeThree.BoostNext
