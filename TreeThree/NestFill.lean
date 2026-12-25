import TreeThree.NestGrowth

/-! Record which letters may occur below a coordinate and how many children take its test. -/
noncomputable section
namespace TreeThree.NestRun
open TreeResearch
open ProfileTrees (E)
open GuardTriple (gain)
open GoucherRuns (weak weakGrow)
open VectorTag (mass hits)
open VectorRun (Allowed Run countdown)
open RayShape (node tip)
open MarkerGrowth (iterate)
open NestGrowth (vec H phi grow rise)
variable {A Q V : Tree 1} {m k i d t z : Nat} {f : Fin m → Tree 1}
  {xs ws : List (Tree 1)} {R : Nat → Tree 1} {C : Nat → Nat → Tree 1}

def Valid (A Q : Tree 1) (R : Nat → Tree 1) (C : Nat → Nat → Tree 1) :=
  ∀ i h, (C i h).n ≤ 2*i+h+4 ∧ ¬ E A (C i h) ∧ E (R i) (C i h) ∧ ¬ E Q (C i h) ∧
    (∀ l, i<l → ¬ E (R l) (C i h)) ∧ ∀ j < h, ¬ E (C i h) (C i j)

def Fill (C : Nat → Nat → Tree 1) (xs : List (Tree 1)) (i d : Nat)
    (ws : List (Tree 1)) :=
  ∃ vs, ws = xs ++ vs ∧ ∀ V ∈ vs, ∃ j h, V = C j h ∧ (j < i ∨ j = i ∧ h < d)

theorem Fill.restrict (e : Fill C xs i d ws) : Fill C xs (i+1) 0 ws := by
  obtain ⟨vs,rfl,p⟩ := e
  refine ⟨vs,rfl,?_⟩
  intro V m
  obtain ⟨j,h,rfl,b⟩ := p V m
  exact ⟨_,_,rfl,.inl (by omega)⟩

theorem Fill.absent (ok : Valid A Q R C) (e : Fill C xs i d ws) :
    hits Q ws = hits Q xs := by
  obtain ⟨vs,rfl,p⟩ := e
  rw [VectorTag.hits_append,VectorTag.hits_zero (xs:=vs),Nat.add_zero]
  intro V m
  obtain ⟨j,h,rfl,_⟩ := p V m
  exact (ok j h).2.2.2.1

theorem Fill.record {r : Nat} (ok : Valid A Q R C)
    (e : Fill C (xs ++ List.replicate r (C i d)) i d ws) :
    Fill C xs i (d+1) ws ∧ hits (C i d) ws = hits (C i d) xs + r := by
  obtain ⟨vs,rfl,p⟩ := e
  constructor
  · refine ⟨List.replicate r (C i d) ++ vs,List.append_assoc ..,?_⟩
    intro V m
    rcases List.mem_append.mp m with a|a
    · exact ⟨_,_,(List.mem_replicate.mp a).2,.inr ⟨rfl,by omega⟩⟩
    obtain ⟨j,h,rfl,b⟩ := p V a
    exact ⟨_,_,rfl,by omega⟩
  have zero : hits (C i d) vs = 0 := by
    apply VectorTag.hits_zero
    intro V m
    obtain ⟨j,h,rfl,b⟩ := p V m
    rcases b with lt | ⟨rfl,lt⟩
    · exact fun u => (ok j h).2.2.2.2.1 i lt (ProfileTrees.law.trans (ok i d).2.2.1 u)
    exact (ok j d).2.2.2.2.2 h lt
  simp [zero]

#print axioms Fill.restrict
#print axioms Fill.absent
#print axioms Fill.record
end TreeThree.NestRun
end
