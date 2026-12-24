import TreeThree.StrictSeedsProbe

/-! A binary comb can record the children at a maximum-degree root
in each of two restricted domains. The order chosen for children
can be arbitrary, since only reflection is needed. -/
noncomputable section
namespace TreeThree.InsideTerminal
open TreeResearch
open ProfileTrees (E)
open RayShape (node align project tipIn bush ray)
open StarWarm (graft)
open CombLevels (Word tree forks weight)
variable {d k : Nat} {f g : Fin d → Tree 1} {T V : Tree 1}

def word (f : Fin d → Tree 1) : Word :=
  ⟨0,List.ofFn (fun i => (f i).n)⟩

theorem depth (f : Fin d → Tree 1) : forks (word f) = d := by
  simp [forks,word]

theorem price (f : Fin d → Tree 1) :
    (tree (word f)).n = (node f).n + 2*d := by
  rw [CombLevels.cost,weight,depth,RayShape.total]
  simp [word,List.sum_ofFn]

theorem slots {m : Nat} {u v : Fin m → Nat}
    (h : CombReplay.fits (List.ofFn u) (List.ofFn v)) (i : Fin m) : u i ≤ v i := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ,CombReplay.fits] at h
    cases i using Fin.cases with
    | zero => exact h.1
    | succ i => exact ih h.2 i

theorem sizes (e : E (tree (word f)) (tree (word g))) (i) : (f i).n ≤ (g i).n := by
  have h := (CombLevels.coordOrder ((depth f).trans (depth g).symm)).mp e
  exact slots (u:=fun j => (f j).n) (v:=fun j => (g j).n) h.2 i

theorem simple (b : Bool) (m : ¬ E (ray (!b) 3) T) : E T (ray b T.n) := by
  cases b
  · exact RayShape.starOf m
  exact RayShape.pathOf m

theorem reflect (b : Bool)
    (h : ∀ i, ¬ E (ray (!b) 3) (f i)) (l : ∀ i, ¬ E (ray (!b) 3) (g i))
    (e : E (tree (word f)) (tree (word g))) : E (node f) (node g) := by
  apply align id Function.injective_id
  intro i
  have p := (f i).nonempty
  have q := (g i).nonempty
  exact ProfileTrees.law.trans (simple b (h i)) (ProfileTrees.law.trans
    (RayShape.mono b p (sizes e i))
    (TrioNext.reverse (simple b (l i)) (RayShape.size b q).symm))

def terminal (f : Fin (k+1) → Tree 1) := graft k (tree (word f))

theorem fee (f : Fin (k+1) → Tree 1) : (terminal f).n = (node f).n + 3*(k+1) := by
  rw [terminal,StarWarm.price,price]; omega

theorem children {f : Fin (k+1) → Tree 1} (b : Bool)
    (m : ¬ E (graft k (ray (!b) 3)) (node f)) (i) : ¬ E (ray (!b) 3) (f i) := by
  intro e
  apply m
  apply align (Equiv.swap 0 i) (Equiv.swap 0 i).injective
  intro j
  cases j using Fin.cases with
  | zero => rw [Equiv.swap_apply_left]; exact e
  | succ _ => exact tipIn _

theorem back {f g : Fin (k+1) → Tree 1} (b : Bool)
    (m : ¬ E (graft k (ray (!b) 3)) (node f))
    (n : ¬ E (graft k (ray (!b) 3)) (node g))
    (e : E (terminal f) (terminal g)) : E (node f) (node g) :=
  reflect b (children b m) (children b n) (StarWarm.reflect e)

#print axioms depth
#print axioms price
#print axioms slots
#print axioms sizes
#print axioms simple
#print axioms reflect
#print axioms fee
#print axioms children
#print axioms back
end TreeThree.InsideTerminal
end
