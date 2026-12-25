import TreeThree.InsideMarkers

/-! A comb with a fixed number of forks records a variable-length
list of star children or path children by padding with zeroes. -/
noncomputable section
namespace TreeThree.AfterSpikeCode
open TreeResearch
open ProfileTrees (E)
open RayShape (align node up bush tip chain ray)
open GuardPair (fork)
open CombLevels (Word tree forks weight)
variable {d m n : Nat} {f : Fin m → Tree 1} {g : Fin n → Tree 1}
  {X Y : Tree 1}

def entry (d : Nat) (f : Fin m → Tree 1) (i : Fin d) : Nat :=
  if h : i.val < m then (f ⟨i.val,h⟩).n else 0

def tuple (d : Nat) (f : Fin m → Tree 1) : Word := ⟨0,List.ofFn (entry d f)⟩

theorem depth (d : Nat) (f : Fin m → Tree 1) : forks (tuple d f) = d := by
  simp [forks,tuple]

theorem price (le : m ≤ d) (f : Fin m → Tree 1) :
    (tree (tuple d f)).n = (node f).n + 2*d := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [CombLevels.cost,weight,depth,RayShape.total]
  simp only [tuple,List.sum_ofFn,Fin.sum_univ_add]
  have a (i : Fin m) : entry (m+r) f (Fin.castAdd r i) = (f i).n := by
    simp [entry]
  have b (i : Fin r) : entry (m+r) f (Fin.natAdd m i) = 0 := by
    simp [entry]
  simp [a,b]

theorem coords (e : E (tree (tuple d f)) (tree (tuple d g))) (i : Fin d) :
    entry d f i ≤ entry d g i := by
  have h := (CombLevels.coordOrder ((depth d f).trans (depth d g).symm)).mp e
  exact InsideTerminal.slots (u:=entry d f) (v:=entry d g) h.2 i

theorem reflect (b : Bool) (le : m ≤ d)
    (s : ∀ i, ¬ E (ray (!b) 3) (f i)) (t : ∀ i, ¬ E (ray (!b) 3) (g i))
    (e : E (tree (tuple d f)) (tree (tuple d g))) : E (node f) (node g) := by
  have present (i : Fin m) : i.val < n := by
    by_contra h
    have a := coords e (Fin.castLE le i)
    have pos := (f i).nonempty
    simp [entry,h] at a
    omega
  let p (i : Fin m) : Fin n := ⟨i.val,present i⟩
  apply align p
  · intro i j h
    exact Fin.ext (congrArg (Fin.val (n:=n)) h)
  intro i
  have cmp : (f i).n ≤ (g (p i)).n := by
    simpa [entry,present i,p] using coords e (Fin.castLE le i)
  exact ProfileTrees.law.trans (InsideTerminal.simple b (s i)) (ProfileTrees.law.trans
    (RayShape.mono b (f i).nonempty cmp)
    (TrioNext.reverse (InsideTerminal.simple b (t (p i)))
      (RayShape.size b (g (p i)).nonempty).symm))

theorem misses (w : Word) :
    ¬ E (bush 3) (tree w) ∧ ¬ E (fork (chain 1) (chain 1)) (tree w) := by
  refine ⟨StarWarm.combLow w,fun h => ?_⟩
  apply OuterReserveObstruction.avoidsFork (CombLevels.letters w)
  exact (NativeBranches.exact ..).mpr (ProfileTrees.law.trans Inside.doubleEdge h)

private theorem arity (h : ¬ E (bush (d+1)) X) (incl : E (node f) X) : m ≤ d := by
  by_contra! bad
  exact h (ProfileTrees.law.trans (RayShape.anyBush f bad) incl)

private theorem omits {V : Tree 1} (h : ¬ E (up V) X) (incl : E (node f) X) (i) :
    ¬ E V (f i) := by
  intro e
  exact h (ProfileTrees.law.trans (align (fun _ => i)
    (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => e)) incl)

theorem simple (d : Nat) (b : Bool) :
    ∃ c : Tree 1 → Word,
      (∀ X, ¬ E (bush (d+1)) X → ¬ E (up (ray (!b) 3)) X →
        (tree (c X)).n = X.n + 2*d) ∧
      (∀ X Y, ¬ E (bush (d+1)) X → ¬ E (up (ray (!b) 3)) X →
        ¬ E (bush (d+1)) Y → ¬ E (up (ray (!b) 3)) Y →
        E (tree (c X)) (tree (c Y)) → E X Y) := by
  choose m f a v sz using RayShape.split
  refine ⟨fun X => tuple d (f X),?_,?_⟩
  · intro X hx _
    rw [price (arity hx (v X)),sz X]
  intro X Y hx x _ y e
  exact ProfileTrees.law.trans (a X) (ProfileTrees.law.trans
    (reflect b (arity hx (v X)) (omits x (v X)) (omits y (v Y)) e) (v Y))

#print axioms depth
#print axioms price
#print axioms coords
#print axioms reflect
#print axioms misses
#print axioms simple
end TreeThree.AfterSpikeCode
end
