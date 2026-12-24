import TreeThree.FanHit
import TreeThree.FanTests

/-! Saturation bounds the binary charts of all high moves after the cut. -/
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

theorem bushIn (n : Nat) : E (real (marker n 1)) (RayShape.bush n) := by
  unfold RayShape.bush RayShape.node
  rw [marker,marker]
  exact (NativeBranches.exact ..).mp
    ((constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ e => e,fun _ => leafAt _⟩))

theorem bound {s : Nat} (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d)
    (large : 1000*d ≤ s) (compile : Compilation d j) : ChartBound d j s := by
  intro pre y rest play all opt first low X hx high
  have a := all X (List.mem_append_right _ (.tail _ hx))
  let h := s + pre.length
  apply FanChart.compact (d:=d) (by omega)
  · intro e
    exact a.1.1 ((NativeBranches.exact ..).mpr (ProfileTrees.law.trans (bushIn _) e))
  intro tall
  have z : Enters (D d j) (present X) := Classical.byContradiction high
  obtain ⟨_,_,cross⟩ := splitLegal (xs:=pre) (ys:=y::rest) play
  have avoid (Q : Mono) (u : Enters Q (present X)) (hit : ∃ U ∈ pre, E U (real Q)) : False := by
    obtain ⟨U,b,c⟩ := hit
    exact cross _ b _ (.tail _ hx) (ProfileTrees.law.trans c
      (ProfileTrees.law.trans ((NativeBranches.exact ..).mp u) (RayShape.back _)))
  rcases height (k:=h) (by omega : 1 ≤ d) ((NativeBranches.exact ..).mpr tall) z with w|w|w
  · exact avoid _ w (familyHit hd hj le large compile play all opt first low
      (familyAbove hd hj le) (domAbove d j h))
  · exact avoid _ w (familyHit hd hj le large compile play all opt first low
      (familyInside hd hj le) (domInside d j h))
  exact avoid _ w (familyHit hd hj le large compile play all opt first low
    (familyBeside hd hj le) (domBeside d j h))

#print axioms bushIn
#print axioms bound
end TreeThree.FanCut
end
