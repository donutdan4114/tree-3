import TreeThree.InsideWarmWide
import TreeThree.OneSpare

/-! Four marked trees increase the allowance from n+6 to n+10.
After that the free child has room for the seven-vertex payload. -/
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

def warm (n : Nat) : List (Tree 1) :=
  [triple n,wide (n+1) (chain 2) (chain 2),wide (n+1) (bush 2) (bush 2),
   wide (n+1) (chain 2) (bush 2)]

theorem warmPlay (hn : 4 ≤ n) : TreeLegal (n+1+6) (warm n) := by
  have a : ¬ E (A (n+2)) (chain 2) := smallNo (by rw [chainSize]; omega)
  have b : ¬ E (A (n+2)) (bush 2) := smallNo (by rw [bushSize]; omega)
  have l : 2 ≤ (chain 2).n := by simp
  have r : 2 ≤ (bush 2).n := by simp
  unfold warm
  refine ⟨?_,?_,?_,?_,?_,?_,?_,by simp,trivial⟩
  · rw [StrictSeeds.tripleSize]
  · intro V h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact noTriple a a
    · exact noTriple b b
    exact noTriple a b
  · rw [wideSize,chainSize]
  · intro V h e
    rcases List.mem_cons.mp h with rfl|h
    · exact (recovery l l b b e).elim (fun v => RayShape.banPath _ v.1)
        (fun v => RayShape.banPath _ v.1)
    obtain rfl := List.mem_singleton.mp h
    exact (recovery l l a b e).elim (fun v => RayShape.banPath _ v.2)
      (fun v => RayShape.banPath _ v.1)
  · rw [wideSize,bushSize]; omega
  · intro V h e
    obtain rfl := List.mem_singleton.mp h
    exact (recovery r r a b e).elim (fun v => RayShape.banFork _ v.1)
      (fun v => RayShape.banFork _ v.2)
  rw [wideSize,chainSize,bushSize]; omega

theorem warmSpec (hn : 4 ≤ n) (m : T ∈ warm n) :
    Big (n+2) T ∧ Mark (n+1) T := by
  have a : ¬ E (A (n+2)) (chain 2) := smallNo (by rw [chainSize]; omega)
  have b : ¬ E (A (n+2)) (bush 2) := smallNo (by rw [bushSize]; omega)
  have l : 2 ≤ (chain 2).n := by simp
  have r : 2 ≤ (bush 2).n := by simp
  have big : 5 ≤ n+1 := by omega
  simp only [warm,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨StrictSeeds.tripleBig hn,.inl (StrictSeeds.extendsSpike _)⟩
  · exact ⟨wideBig big l l a a,.inl (markedWide _ l l)⟩
  · exact ⟨wideBig big r r b b,.inl (markedWide _ r r)⟩
  exact ⟨wideBig big l r a b,.inl (markedWide _ l r)⟩

theorem noTwoLong (a : 3 ≤ C.n) (b : 3 ≤ D.n)
    (miss : ¬ E (A (n+1)) V) : ¬ E (wide n C D) (two n V) := by
  intro e
  have t : ¬ E (A (n+1)) (chain 1) := smallNo (by rw [chainSize]; omega)
  rcases recovery (by omega : 2 ≤ C.n) (by omega : 2 ≤ D.n) miss t e with h|h
  · exact noSmall (by rw [chainSize]; omega : (chain 1).n < D.n) h.2
  exact noSmall (by rw [chainSize]; omega : (chain 1).n < C.n) h.1

theorem warmAvoid (m : T ∈ warm n) (miss : ¬ E (A (n+2)) V) :
    ¬ E T (two (n+1) V) := by
  simp only [warm,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact noTriple miss (smallNo (by rw [chainSize]; omega : (chain 1).n < n+2+1+1))
  · exact noTwoLong (by simp) (by simp) miss
  · exact noTwoLong (by simp) (by simp) miss
  exact noTwoLong (by simp) (by simp) miss

theorem variableRow (hn : 5 ≤ n) :
    ∃ us : List (Tree 1), TreeLegal (n+6) us ∧ 2^(1000*Trio.initial) ≤ us.length ∧
      ∀ T ∈ us, Big (n+1) T ∧ Mark n T := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  obtain ⟨vs,p,len,low⟩ := StarWarm.payload
  have miss (V) (m : V ∈ vs) : ¬ E (A (j+2)) V := fun e =>
    (low V m).2 (ProfileTrees.law.trans (StarWarm.more (by omega : 7 ≤ j+3)) e)
  have tail := OneSpare.twoPlay (j+1) p (fun V m => (low V m).1)
  refine ⟨warm j ++ vs.map (two (j+1)),?_,?_,?_⟩
  · apply DecimalExchange.join (warmPlay (by omega))
    · exact tail
    intro T a U b
    obtain ⟨V,l,rfl⟩ := List.mem_map.mp b
    exact warmAvoid a (miss V l)
  · rw [List.length_append,List.length_map]
    exact len.trans (Nat.le_add_left _ _)
  intro T a
  rcases List.mem_append.mp a with a|a
  · exact warmSpec (by omega) a
  obtain ⟨V,m,rfl⟩ := List.mem_map.mp a
  have l := (low V m).1
  have r : 2 ≤ (chain 1).n := by simp
  exact ⟨wideBig hn l r (miss V m) (smallNo (by rw [chainSize]; omega)),
    .inl (markedWide _ l r)⟩

#print axioms warmPlay
#print axioms warmSpec
#print axioms noTwoLong
#print axioms warmAvoid
#print axioms variableRow
end TreeThree.InsideWarm
end
