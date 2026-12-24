import TreeThree.OneSpareBase

/-! The unary extension of the minimum buys the first two-child row.
Four short trees fill that row. The remaining play has only one nonleaf
child at its root, and starts with room for the seven-vertex payload. -/
noncomputable section
namespace TreeThree.OneSpare
open TreeResearch
open ProfileTrees (E)
open RayShape (node child project align total tip tipSize tipIn chain chainSize bush bushSize
  up upIn upSize edge)
open StarWarm (A B J graft arms noSmall smallNo leaves high)
open MarkedCut (mid)
open UnaryWarm (jSize)

variable {k n : Nat} {T V : Tree 1}

variable {s : Nat} {xs : List (Tree 1)}

theorem twoPlay (n : Nat) (p : TreeLegal s xs) (a : ∀ T ∈ xs, 2 ≤ T.n) :
    TreeLegal (n+3+s) (xs.map (two n)) := by
  induction xs generalizing s with
  | nil => trivial
  | cons T xs ih =>
    rw [List.map_cons]
    refine ⟨by rw [twoSize]; have := p.1; omega,?_,?_⟩
    · intro V m e
      obtain ⟨W,l,rfl⟩ := List.mem_map.mp m
      exact p.2.1 W l (twoBack (a W (.tail _ l)) e)
    rw [Nat.add_assoc (n+3) s 1]
    exact ih p.2.2 (fun U m => a U (.tail _ m))

def prefixRow (n : Nat) : List (Tree 1) :=
  up (J (n+1)) :: StarWarm.short.map (two n)

theorem prefixLength (n : Nat) : (prefixRow n).length = 5 := by
  rw [prefixRow,List.length_cons,List.length_map]
  rfl

theorem prefixPlay (hn : 5 ≤ n) : TreeLegal (n+1+4) (prefixRow n) := by
  have row := twoPlay n StarWarm.shortPlay (fun _ m => (StarWarm.shortSize m).1)
  refine ⟨by rw [upSize,jSize]; omega,?_,row⟩
  intro T m
  obtain ⟨V,a,rfl⟩ := List.mem_map.mp m
  exact noUnary hn (StarWarm.shortSize a).2

theorem prefixMid (hn : 5 ≤ n) (m : T ∈ prefixRow n) : mid (n+1) T := by
  rcases List.mem_cons.mp m with rfl|m
  · exact JointWarm.Middle.raise (by omega) (JointWarm.mid (by omega))
  obtain ⟨V,a,rfl⟩ := List.mem_map.mp m
  exact twoMid hn (StarWarm.shortSize a).1 (StarWarm.shortSize a).2

theorem prefixAvoid (m : T ∈ prefixRow n) (miss : ¬ E (A (n+1)) V) :
    ¬ E T (graft (n+1) V) := by
  rcases List.mem_cons.mp m with rfl|m
  · exact noUnaryGraft miss
  obtain ⟨W,a,rfl⟩ := List.mem_map.mp m
  exact noTwo (StarWarm.shortSize a).1 miss

theorem supply (hk : 6 ≤ k) :
    ∃ us : List (Tree 1), TreeLegal (k+4) us ∧ 2^(1000*Trio.initial) ≤ us.length ∧
      ∀ T ∈ us, mid k T := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  obtain ⟨vs,p,len,small⟩ := StarWarm.payload
  have miss (V) (m : V ∈ vs) : ¬ E (A (n+1)) V :=
    fun e => (small V m).2 (ProfileTrees.law.trans
      (StarWarm.more (by omega : 7 ≤ n+1+1)) e)
  have pay := StarWarm.graftPlay (i:=n+1)
    (l:=n+1+4+(prefixRow n).length) p (by rw [prefixLength]; omega)
  refine ⟨prefixRow n ++ vs.map (graft (n+1)),?_,?_,?_⟩
  · apply DecimalExchange.join (prefixPlay (by omega)) pay
    intro T l U m
    obtain ⟨V,b,rfl⟩ := List.mem_map.mp m
    exact prefixAvoid l (miss V b)
  · rw [List.length_append,List.length_map]
    exact len.trans (Nat.le_add_left _ _)
  intro T m
  rcases List.mem_append.mp m with a|a
  · exact prefixMid (by omega) a
  obtain ⟨V,l,rfl⟩ := List.mem_map.mp a
  exact graftMid (small V l).1 (miss V l)

theorem actual (eq : k = leaves-1) :
    ∃ us : List (Tree 1), TreeLegal (k+4) us ∧ 2^(1000*Trio.initial) ≤ us.length ∧
      ∀ T ∈ us, mid k T :=
  supply (by subst k; decide)


#print axioms twoPlay
#print axioms prefixLength
#print axioms prefixPlay
#print axioms prefixMid
#print axioms prefixAvoid
#print axioms supply
#print axioms actual
end TreeThree.OneSpare
end
