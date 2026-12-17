import TreeThree.Amplify
import TreeThree.Layers

/-! Run lists of combs at decreasing widths, reclaiming the spent
turns in the budget for the next width. Then run every comb layer. -/
namespace TreeThree.Cascade
open Amplify TreeResearch NativeBranches NativeComb CompilerMarkers
open Layers

def finish : Nat → Nat → Nat
  | 0,t => t+1
  | d+1,t => finish d (t + Amplify.length (d+1) (t-(4+12*(d+1))))

theorem advances (d t : Nat) : t < finish d t := by
  induction d generalizing t with
  | zero => exact Nat.lt_succ_self _
  | succ d ih => exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (ih _)

theorem desc {x y : List CombLevels.Word} (h : R x y) :
    x.length ≤ y.length := by
  have bound := subLen (listReflect (marker 3 1) (x.map data) (y.map data) (safe y) h)
  simpa only [List.length_map] using bound

theorem sweep (d t : Nat) (fit : 4+12*d ≤ t) :
    ∃ xs, Runs t xs ∧ (∀ x ∈ xs, x.length ≤ d) ∧ t+xs.length = finish d t := by
  induction d generalizing t with
  | zero =>
    exact ⟨[[]],⟨show 4 ≤ t from fit,by simp,trivial⟩,by simp,rfl⟩
  | succ d ih =>
    obtain ⟨xs,hx,dim,len⟩ := construct (d+1) (t-(4+12*(d+1)))
    rw [Nat.add_sub_of_le fit] at hx
    obtain ⟨ys,hy,small,last⟩ := ih (t+xs.length) (by omega)
    refine ⟨xs++ys,DecimalExchange.join hx hy ?_,?_,?_⟩
    · intro x hx y hy e
      have := dim x hx
      have := small y hy
      have := desc e
      omega
    · intro z hz
      rcases List.mem_append.mp hz with h|h
      · exact (dim z h).le
      · exact Nat.le.step (small z h)
    · rw [List.length_append,←Nat.add_assoc,last,finish,len]

theorem native (d t : Nat) (fit : 4+12*d ≤ t) :
    ∃ xs : List Mono, TreeLegal t (xs.map real) ∧
    (∀ x ∈ xs, OuterAbsorption.Noncomb (real x)) ∧ t+xs.length = finish d t := by
  obtain ⟨ys,h,_,endp⟩ := sweep d t fit
  refine ⟨ys.map encode,?_,?_,by rwa [List.length_map]⟩
  · rw [List.map_map]
    exact TreeResearch.transfer output (fun e => (NativeBranches.exact ..).mpr e)
      (fun _ => Nat.le_refl _) h
  · intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact outside y

theorem gain {r d t : Nat} (fit : 4+12*d ≤ t) (start : t ≤ MultiOrder.W r) :
    finish d t ≤ TREEn.u r := by
  obtain ⟨xs,h,allow,endp⟩ := native d t fit
  have cap := (GlobalExchange.peakSpec (MultiOrder.W r) OuterAbsorption.Noncomb).2 _
    (relax h start) (by
      intro T hT
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hT
      exact allow x hx)
  rw [List.length_map] at cap
  rw [←endp]
  exact Nat.add_le_add start cap

def close (t : Nat) := run 0 (top t+1) t

/-- Closing with all fork counts, including 2, 1 and 0, is legal against
every preceding list code because each such code contains a ternary fork. -/
theorem full (d t : Nat) (fit : 4+12*d ≤ t) :
    ∃ xs : List Mono, TreeLegal t (xs.map real) ∧ t+xs.length = close (finish d t) := by
  obtain ⟨ys,ok,avoid,len⟩ := native d t fit
  obtain ⟨zs,hz,_,lz⟩ := blocks 0 (top (finish d t)+1) (finish d t)
  refine ⟨ys++zs.map data,?_,?_⟩
  · rw [List.map_append,List.map_map]
    refine DecimalExchange.join ok ?_ ?_
    · rw [List.length_map,len]
      exact hz
    · intro a ha b hb cmp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
      exact avoid x hx (OuterReserveIdeal.downward _ _ cmp ⟨z,CombLevels.canonical z⟩)
  · rw [List.length_append,List.length_map,←Nat.add_assoc,len]
    exact lz

end TreeThree.Cascade
