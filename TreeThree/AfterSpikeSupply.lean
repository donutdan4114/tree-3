import TreeThree.AfterSpikeArms
import TreeThree.InsideLength

/-! A long prefix of unmixed strict pairs above any of the three
spike-avoiding minima. The fixed arm equals the first variable arm,
so its size is bounded by the initial one-arm allowance. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip tipIn tipSize chain chainSize bush bushSize up upIn upSize edge)
open GuardPair (fork forkSize)
open StarWarm (A B J graft arms leaves noSmall smallNo)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open PairStart (Big row aa ff dd)
open StrictSeeds (spike form)
variable {n : Nat} {T V W X Y : Tree 1}
variable {i : Fin 4}

private theorem fixed (n : Nat) (W : Tree 1) (fee : W.n ≤ n+6)
    {us : List (Tree 1)} (p : TreeLegal (n+6) us) :
    Play (3*(n+4)+4) (us.map (row (n+1) W)) := by
  refine StarWarm.mapped (f:=row (n+1) W) (i:=2*n+10) ?_ ?_ p (by omega)
  · intro U V e
    have put (T) : row (n+1) W T = TagTail.put ![B (n+1),W,W] 2 T := by
      funext j
      rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl <;> rfl
    rw [put,put] at e
    exact Second.putCancel e
  intro V
  rw [row,cost3,bSize]
  omega

theorem supplyLong (hn : 5 ≤ n) (nz : i ≠ 0) :
    ∃ xs : List Trio, Play (3*(n+4)+4) xs ∧ 2^60 ≤ xs.length ∧
      ∀ x ∈ xs, Inside.Rest n x ∧ ∃ T V, x = row (n+1) T V ∧
        Above n (form n i) T ∧ Above n (form n i) V := by
  obtain ⟨us,p,l,h⟩ := armsPlay hn nz
  cases us with
  | nil => rw [List.length_nil] at l; omega
  | cons T us =>
    refine ⟨_,fixed n T p.1 p,by rwa [List.length_map],?_⟩
    intro x m
    obtain ⟨V,q,rfl⟩ := List.mem_map.mp m
    have a := h T (.head _)
    have b := h V q
    exact ⟨(Inside.rest hn T V a.1 b.1).mpr (.inl a.2.1),T,V,rfl,a,b⟩

theorem supply (eq : n+1 = leaves-1) {i : Fin 4} (nz : i ≠ 0) :
    ∃ xs : List Trio, Play (3*(n+4)+4) xs ∧ 4*(n+4) ≤ xs.length ∧
      ∀ x ∈ xs, Inside.Rest n x ∧ ∃ T V, x = row (n+1) T V ∧
        Above n (form n i) T ∧ Above n (form n i) V := by
  unfold leaves at eq
  obtain ⟨xs,p,l,h⟩ := supplyLong (n:=n) (by omega) nz
  exact ⟨xs,p,by omega,h⟩

#print axioms supplyLong
#print axioms supply
end TreeThree.AfterSpike
end
