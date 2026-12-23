import TreeThree.DiagonalNext
import TreeThree.BoostWindow

/-! The arithmetic marker floor can be charged to the older explicit
guarantee. This lets all three projected floors increase strictly. -/
namespace TreeThree.DiagonalNext
open GoucherRuns (weak)
open MarkerLift (S gain)
open TreeResearch GlobalExchange

private theorem carry {t n : Nat} {xs : List (Tree 1)} (h : TreeLegal t xs) (le : t ≤ n+1) :
    xs.length ≤ weak n := (peakSpec (n+1) (fun _ : Tree 1 => True)).2 _ (relax h le) (fun _ _ => trivial)

private theorem starting {n d : Nat} (large : 255 ≤ n) (budget : 4+12*d ≤ 254) :
    Bootstrap.initial d ≤ n + weak n := by
  obtain ⟨xs,h,len⟩ := Cascade.full d 254 budget
  have hi := carry (n:=n) h (by omega)
  rw [List.length_map] at hi
  unfold Bootstrap.initial
  omega

theorem funded : S ≤ SafeBound.count := by
  have b := SafeBoost.baseSize
  unfold SafeBound.base at b
  have lo : HighFan.count + weak HighFan.count < SafeBound.count := by
    obtain ⟨a,b,c,d,_⟩ := SafeBound.growth
    exact ((a.trans_le b).trans c).trans d
  exact (starting (n:=HighFan.count) (d:=19) (by omega) (by decide)).trans lo.le

theorem marked : S + gain ≤ SafeBoost.count := by
  obtain ⟨_,xs,h,len,_⟩ := MarkerLift.marked
  have money := funded
  have hi := carry (n:=SafeBound.count) (MarkerProduct.physical.mpr h) (by omega)
  rw [List.length_map,len] at hi
  obtain ⟨a,b,_⟩ := SafeBoost.growth
  omega

private theorem floor {s m n y : Nat} (seed : y+3 < s) (credit : s+m ≤ n) :
    MarkerBound.estimate y s m ≤ n + weak n := by
  have cascade {d t : Nat} (ok : 4+12*d ≤ t) (room : t ≤ n+1) :
      Cascade.finish d t ≤ t+weak n := by
    obtain ⟨xs,h,_,len⟩ := Cascade.native d t ok
    have hi := carry h room
    rw [List.length_map] at hi
    omega
  have a := cascade (d:=Amplify.depth (s-3)) (t:=s) (by unfold Amplify.depth; omega) (by omega)
  have b := cascade (d:=Amplify.depth (s+m-3)) (t:=s+m)
    (by unfold Amplify.depth; omega) (by omega)
  let d := Amplify.depth y
  obtain ⟨xs,h,_,len⟩ := Amplify.construct d d
  have good : TreeLegal (n+1) (xs.map Amplify.output) :=
    TreeResearch.transfer Amplify.output (fun e => (NativeBranches.exact ..).mpr e)
      (fun _ => Nat.le_refl _) (relax h (by unfold d Amplify.depth; omega))
  have hi := carry good (Nat.le_refl _)
  rw [List.length_map,len] at hi
  unfold d at hi
  unfold MarkerBound.estimate Bootstrap.noncomb
  omega

theorem oldFloor : MarkerBound.floor ≤ prior :=
  floor (s:=S) (m:=gain) (n:=BoostNext.count) (Bootstrap.beats 19)
    (marked.trans ((Nat.le_add_right _ _).trans BoostWindow.stronger.le))

#print axioms oldFloor
end TreeThree.DiagonalNext
