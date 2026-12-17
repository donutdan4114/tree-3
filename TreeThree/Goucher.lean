import TreeThree.GoucherStart
import TreeThree.GoucherPre

/-! A strict comparison with the five-iteration lower bound in
A. P. Goucher, Fast-growing functions revisited, Theorem 1 (2020).
The weak function here uses the turn-i bound x+i, starting at i=1. -/
namespace TreeThree.Goucher
open TreeResearch GlobalExchange FundingTail GoucherShape GoucherRuns GoucherStart
open NativeBranches (real)
open MarkerGrowth (iterate)
open FriedmanOrderBridge (TREE)

noncomputable def improved := iterate f (reserve+1) 8

theorem strict : benchmark < improved := by
  have first := fGrow 8
  have second := fGrow (f 8)
  exact more (by unfold reserve; omega)

theorem colour : improved + 21 ≤ W := by
  obtain ⟨xs,ok,count,form⟩ := build
  have fit : shallow.extra+2*reserve+8+8 ≤ 9+xs.length := by
    change 1+2*reserve+8+8 ≤ _
    omega
  obtain ⟨ys,play,longer,all⟩ := outer shallow reserve 8 (9+xs.length) (by decide) fit
  have post := DecimalExchange.join ok play (by
    intro T ht U hu e
    obtain ⟨a,b,pos,X,rfl⟩ := form T ht
    obtain ⟨c,d,_,_,Y,rfl⟩ := all U hu
    exact GoucherReflect.separated pos ((NativeBranches.exact ..).mpr e))
  have pref := GoucherPre.initial
  have full := DecimalExchange.join pref
    (show TreeLegal (2+(pre.map real).length) (xs++ys) from post) (by
      intro T ht U hu e
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp ht
      rcases List.mem_append.mp hu with h|h
      · obtain ⟨a,b,_,X,rfl⟩ := form U h
        exact GoucherPre.avoidCrown hP ((NativeBranches.exact ..).mpr e)
      · obtain ⟨c,d,_,_,Y,rfl⟩ := all U h
        exact GoucherPre.avoidBody hP ((NativeBranches.exact ..).mpr e))
  have cap := (peakSpec 2 hasB).2 _ full (by
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp h
      exact GoucherPre.containsB hP
    rcases List.mem_append.mp h with hx|hy
    · obtain ⟨a,b,pos,X,rfl⟩ := form T hx
      exact deep.mark pos
    · obtain ⟨a,b,_,bp,X,rfl⟩ := all T hy
      exact shallow.mark (by omega))
  have size : (pre.map real).length=7 := rfl
  rw [List.length_append,List.length_append,size] at cap
  unfold W improved
  omega

theorem stronger : improved < TREE 3 := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  have := FundingTail.protect (fun _ => True)
  have := colour
  omega

theorem comparison : iterate f 5 8 < iterate f (f (f 8)+1) 8 ∧
    iterate f (f (f 8)+1) 8 < TREE 3 :=
  ⟨strict,stronger⟩

#print axioms strict
#print axioms colour
#print axioms comparison
end TreeThree.Goucher
