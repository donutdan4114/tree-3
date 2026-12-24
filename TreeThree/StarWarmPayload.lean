import TreeThree.StarWarmBase

/-! A short path countdown and a long play of degree at most six.
Two graft rows bring the starting allowance for the binary combs to 13. -/
noncomputable section
namespace TreeThree.StarWarm
open TreeResearch
open ProfileTrees (E)
open RayShape (bush chain tip)
open CombReplay (tower)
open Bound (ack ack_four)
open Layers (run step step_advances)
variable {k : Nat} {T U : Tree 1}

private theorem towerUp {m n : Nat} (h : m ≤ n) : tower m ≤ tower n := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [tower]
    exact ih.trans (Nat.lt_two_pow_self.le)

private theorem hugeAux (n : Nat) : 2^n + 13 ≤ 2^(n+13) := by
  rw [Nat.pow_add]
  have pos := Nat.pow_pos (n:=n) (by decide : 0 < 2)
  omega

private theorem start : 2^60 ≤ tower 4 := by
  rw [show 4=3+1 by rfl,tower]
  exact Nat.pow_le_pow_right (by decide) (by decide : 60 ≤ tower 3)

private theorem first {n : Nat} (cap : n+13 ≤ 2^60) : 2^n+13 ≤ tower 5 := by
  rw [show 5=4+1 by rfl,tower]
  exact (hugeAux _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (cap.trans start))

private theorem end2 (n : Nat) : tower (n+2) ≤ step 2 (n+6) := by
  rw [step, if_neg (by omega), if_neg (by omega), show n+6-(2*2+2)=n by omega]
  change tower (n+2) ≤ ack 4 n + 5
  rw [← ack_four]
  exact Nat.add_le_add_left (by decide : 3 ≤ 5) _

private theorem adv (l : Nat) : step 2 l ≤ run 1 2 l := by
  rw [run,run,run]
  exact step_advances 1 _

private theorem huge {n : Nat} (cap : n+13 ≤ 2^60) : 2^n + 13 ≤ run 1 2 13 :=
  (first cap).trans ((towerUp (by decide : 5 ≤ 9)).trans ((end2 7).trans (adv 13)))

theorem smallNo (lt : T.n < k+1) : ¬ E (bush k) T := by
  intro e
  have h := ProfileTrees.mono e
  rw [RayShape.bushSize] at h
  omega

theorem noSmall (lt : U.n < T.n) : ¬ E T U :=
  fun e => (not_le_of_gt lt) (ProfileTrees.mono e)

def short := [bush 2,chain 3,chain 2,chain 1]
def tiny := short ++ [chain 0]

theorem tinyPlay : TreeLegal 3 tiny := by
  unfold tiny short
  simp only [List.cons_append,List.nil_append]
  refine ⟨by simp,?_,by simp,?_,by simp,?_,by simp,?_,by simp,by simp,trivial⟩
  · intro x m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> exact RayShape.banFork _
  · intro x m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> exact noSmall (by simp)
  · intro x m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact noSmall (by simp)
  · intro x m
    obtain rfl := List.mem_singleton.mp m
    exact noSmall (by simp)

theorem shortPlay : TreeLegal 3 short := (GlobalExchange.splitLegal (xs:=short) (ys:=[chain 0]) tinyPlay).1

theorem shortSize (m : T ∈ short) : 2 ≤ T.n ∧ T.n ≤ 4 := by
  simp only [short,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> simp

theorem tinySize (m : T ∈ tiny) : T.n ≤ 4 := by
  rcases List.mem_append.mp m with h|h
  · exact (shortSize h).2
  obtain rfl := List.mem_singleton.mp h
  simp

def row5 := tiny.map (graft 4)
def six := graft 5 tip

theorem row5size (m : T ∈ row5) : 2 ≤ T.n ∧ T.n ≤ 9 := by
  obtain ⟨U,u,rfl⟩ := List.mem_map.mp m
  rw [price]
  have := tinySize u
  omega

theorem row5low (m : T ∈ row5) : ¬ E (bush 6) T := by
  obtain ⟨U,u,rfl⟩ := List.mem_map.mp m
  exact avoid (by decide) (smallNo (by have := tinySize u; omega))

theorem row5high (m : T ∈ row5) : E (bush 5) T := by
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp m
  exact high _ _

theorem row5Play : TreeLegal 8 row5 :=
  graftPlay tinyPlay (by decide)

/-- Stop after the one-fork layer. The zero-fork countdown would
reach a singleton, whose graft is only the smaller star. -/
theorem combRow : ∃ xs : List (Tree 1), TreeLegal 13 xs ∧
    2^(1000*Trio.initial) ≤ xs.length ∧ ∀ U ∈ xs, 2 ≤ U.n ∧ ¬ E (bush 3) U := by
  obtain ⟨xs,ok,low,len⟩ := Layers.blocks 1 2 13
  refine ⟨_,ok,?_,?_⟩
  · rw [List.length_map]
    have h := huge (n:=1000*Trio.initial) (by decide)
    rw [←len,Nat.add_comm] at h
    exact Nat.le_of_add_le_add_left h
  intro U m
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
  refine ⟨?_,combLow w⟩
  rw [CombLevels.cost,CombLevels.weight]
  have := low _ mw
  omega

theorem payload : ∃ us : List (Tree 1), TreeLegal 7 us ∧
    2^(1000*Trio.initial) ≤ us.length ∧ ∀ U ∈ us, 2 ≤ U.n ∧ ¬ E (bush 7) U := by
  obtain ⟨xs,ok,len,bin⟩ := combRow
  refine ⟨six :: row5 ++ xs,?_,?_,?_⟩
  · have head : TreeLegal 7 (six::row5) := by
      refine ⟨by simp [six,price],?_,row5Play⟩
      exact fun T m e => row5low m (ProfileTrees.law.trans (high _ _) e)
    apply DecimalExchange.join head
    · exact ok
    intro a m b n e
    have h : E (bush 5) a := by
      rcases List.mem_cons.mp m with rfl|u
      · exact ProfileTrees.law.trans (more (by decide : 5 ≤ 6)) (high _ _)
      exact row5high u
    exact (bin b n).2 (ProfileTrees.law.trans (more (by decide : 3 ≤ 5))
      (ProfileTrees.law.trans h e))
  · rw [List.length_append]; exact len.trans (Nat.le_add_left _ _)
  intro U m
  rcases List.mem_append.mp m with l|r
  · rcases List.mem_cons.mp l with rfl|u
    · exact ⟨by simp [six,price],smallNo (by simp [six,price])⟩
    exact ⟨(row5size u).1,fun e => row5low u
      (ProfileTrees.law.trans (more (by decide : 6 ≤ 7)) e)⟩
  exact ⟨(bin U r).1,fun e => (bin U r).2
    (ProfileTrees.law.trans (more (by decide : 3 ≤ 7)) e)⟩

end TreeThree.StarWarm
end
