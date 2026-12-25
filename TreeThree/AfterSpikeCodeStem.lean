import TreeThree.AfterSpikeCode
import TreeThree.ArmReplay

/-! If no branching vertex has a nonleaf child, the whole tree is
a unary stem ending at a star. A single fork with two run lengths
encodes both counts. -/
noncomputable section
namespace TreeThree.AfterSpikeCode
open TreeResearch
open ProfileTrees (E)
open RayShape (align node up bush tip chain tipIn)
open GuardPair (fork)
open ArmReplay (stem stemSize)
open CombLevels (Word tree forks weight)
variable {a b i j : Nat} {X Y : Tree 1}

private theorem arms (f : Fin (i+2) → Tree 1)
    (miss : ¬ E (fork tip (chain 1)) (node f)) (k) : (f k).n = 1 := by
  have pos := (f k).nonempty
  by_contra bad
  let q := Equiv.swap (1 : Fin (i+2)) k
  let p := Fin.castLE (show 2 ≤ i+2 by omega)
  apply miss
  apply align (q ∘ p) (q.injective.comp (fun {_ _} eq =>
    Fin.ext (congrArg (Fin.val (n:=i+2)) eq)))
  intro u
  rcases (by decide : ∀ u : Fin 2, u = 0 ∨ u = 1) u with rfl|rfl
  · exact tipIn _
  have h : (q ∘ p) 1 = k := Equiv.swap_apply_left ..
  rw [h]
  exact RayShape.edge (by omega : 2 ≤ (f k).n)

private theorem shape (X : Tree 1) (miss : ¬ E (fork tip (chain 1)) X) :
    ∃ a b, E X (stem (bush b) a) ∧ X.n = 1+a+b := by
  obtain ⟨d,f,h,v,s⟩ := RayShape.split X
  match d with
  | 0 =>
    obtain ⟨e,t⟩ := RayShape.tiny f (fun k => k.elim0)
    exact ⟨0,0,ProfileTrees.law.trans h e,s.trans t⟩
  | 1 =>
    have sub := ProfileTrees.law.trans (RayShape.child f 0) v
    obtain ⟨a,b,e,t⟩ := shape (f 0) (fun h => miss (ProfileTrees.law.trans h sub))
    rw [RayShape.degOne] at h s
    rw [RayShape.upSize] at s
    exact ⟨a+1,b,ProfileTrees.law.trans h (RayShape.extend e),by omega⟩
  | d+2 =>
    have m : ¬ E (fork tip (chain 1)) (node f) :=
      fun e => miss (ProfileTrees.law.trans e v)
    obtain ⟨e,t⟩ := RayShape.tiny f (arms f m)
    exact ⟨0,d+2,ProfileTrees.law.trans h e,s.trans t⟩
termination_by X.n
decreasing_by have := RayShape.smaller f 0; omega

private theorem stemOrder (ha : a ≤ i) (hb : b ≤ j) :
    E (stem (bush b) a) (stem (bush j) i) := by
  induction a generalizing i with
  | zero => exact ProfileTrees.law.trans (StarWarm.more hb) (ArmReplay.stemIn _ i)
  | succ a ih =>
    cases i with
    | zero => omega
    | succ i => exact RayShape.extend (ih (by omega))

private def data (X : Tree 1) : Nat × Nat := by
  classical
  exact if h : ¬ E (fork tip (chain 1)) X then
    ⟨(shape X h).choose,(shape X h).choose_spec.choose⟩ else (0,0)

private theorem spec (miss : ¬ E (fork tip (chain 1)) X) :
    E X (stem (bush (data X).2) (data X).1) ∧ X.n = 1+(data X).1+(data X).2 := by
  rw [data,dif_pos miss]
  exact (shape X miss).choose_spec.choose_spec

def oneFork (X : Tree 1) : Word := ⟨(data X).1,[(data X).2]⟩

theorem onePrice (miss : ¬ E (fork tip (chain 1)) X) :
    (tree (oneFork X)).n = X.n + 2 := by
  rw [CombLevels.cost,(spec miss).2]
  simp [oneFork,weight,forks]

theorem oneReflect (s : ¬ E (fork tip (chain 1)) X) (t : ¬ E (fork tip (chain 1)) Y)
    (e : E (tree (oneFork X)) (tree (oneFork Y))) : E X Y := by
  have h := (CombLevels.coordOrder
    (show forks (oneFork X) = forks (oneFork Y) from rfl)).mp e
  obtain ⟨a,_⟩ := spec s
  obtain ⟨b,c⟩ := spec t
  exact ProfileTrees.law.trans a (ProfileTrees.law.trans
    (stemOrder (i:=(data Y).1) (j:=(data Y).2) h.1 h.2.1)
    (TrioNext.reverse b (by rw [stemSize,RayShape.bushSize,c]; omega)))

#print axioms onePrice
#print axioms oneReflect
end TreeThree.AfterSpikeCode
end
