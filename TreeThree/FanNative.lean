import TreeThree.FanBase

/-! Decomposition of unordered trees and comparison through chains of forks. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open NativeComb (Mono leaf ident compose leafAt push)
open NativeBranches (graft real Enters constructorLaw)
open NativeAddresses (present)
open CompilerMarkers (marker pair pairKids enterChild embSize)
open MarkerRank (stem unary)
open BinSaturation (packed)
variable {n m d j k h : Nat} {S T U V : Mono} {f : Fin m → Mono}

theorem splitMono (T : Mono) :
    ∃ m, ∃ f : Fin m → Mono, Enters T (graft 0 f) ∧ Enters (graft 0 f) T := by
  obtain ⟨m,f,l,r,_⟩ := RayShape.split (real T)
  exact ⟨m,fun i => present (f i),(NativeBranches.exact ..).mpr l,
    (NativeBranches.exact ..).mpr r⟩

theorem shrink (f : Fin m → Mono) (i : Fin m) : (f i).nodes.length < (graft 0 f).nodes.length := by
  rw [MarkerRank.sizeGraft]
  rw [List.finRange,List.map_ofFn,List.sum_ofFn]
  have : (f i).nodes.length ≤ ∑ j, (f j).nodes.length :=
    Finset.single_le_sum (f:=fun j => (f j).nodes.length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [Function.comp_def,id]
  omega

theorem through (a : Enters S T) (i : Nat) : Enters (packed i S) (packed i T) := by
  induction i with
  | zero => exact a
  | succ i ih =>
    exact (NativeComb.step ..).mpr (.inl ⟨le_rfl,ih⟩)

theorem belowPacked (T : Mono) (l : n ≤ m) : Enters (packed n T) (packed m T) := by
  induction m with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero l; exact ident _
  | succ m ih =>
    by_cases e : n = m+1
    · rw [e]; exact ident _
    exact enterChild _ (NativeComb.arms true _) (NativeComb.zero true) (ih (by omega))

theorem edgePacked (l : 1 ≤ k) : Enters edge (packed k leaf) := by
  apply compose _ (belowPacked leaf l)
  exact (constructorLaw ..).mpr (.inl ⟨rfl,fun _ => NativeComb.zero true,
    fun _ _ _ => Subsingleton.elim _ _,fun i => leafAt _⟩)

theorem underPair (a b : Fin m) (ne : a ≠ b) (x : Enters S (f a)) (y : Enters T (f b)) :
    Enters (pair S T) (graft 0 f) := by
  apply (constructorLaw ..).mpr
  let p (i : Fin 2) := if i.val = 0 then a else b
  refine .inl ⟨rfl,p,?_,?_⟩
  · intro i j e
    by_cases u : i.val = 0 <;> by_cases v : j.val = 0 <;>
      simp only [p,u,v,↓reduceIte] at e <;> omega
  intro i
  unfold pairKids p
  split
  · exact x
  exact y

#print axioms splitMono
#print axioms shrink
#print axioms through
#print axioms belowPacked
#print axioms edgePacked
#print axioms underPair
end TreeThree.FanCut
end
