import TreeThree.MarkerLift
import TreeThree.BinarySplit

/-! The flagged histories can precede every old list of combs. This
strictly improves the previous arithmetic bound, already at v. -/
namespace TreeThree.MarkerBound
open NativeBranches NativeComb TreeResearch GlobalExchange
open MarkerLift BinarySplit
open CombReplay (tower)

def estimate (n s m : Nat) := max (m+Bootstrap.noncomb n s)
  (Cascade.finish (Amplify.depth (s+m-3)) (s+m))

def floor := estimate (tower 250) S gain

def Fuel (r s m : Nat) := s ≤ MultiOrder.W r ∧
  ∃ X xs, MarkerProduct.Good s xs ∧ xs.length=m ∧ ∀ T∈xs, Enters (Marker.flag X) T

private theorem degree {T : Mono} (e : Enters (CompilerMarkers.marker 3 1) T) :
    high (real T) := fun h => (BinaryNative.binaryIff _).mp h
      (BinaryNative.whole.mpr ((NativeBranches.exact ..).mp e))

private theorem pay {r s m t : Nat} (data : Fuel r s m) {ys : List (List CombLevels.Word)}
    (h : Amplify.Runs t ys) (ok : t ≤ s+m) :
    s+m + ys.length ≤ v r := by
  obtain ⟨supply,X,xs,hx,len,appears⟩ := data
  have first : TreeLegal (MultiOrder.W r) (xs.map real) := relax (MarkerProduct.physical.mpr hx) supply
  have clock : s+m ≤ MultiOrder.W r + (xs.map real).length := by
    rw [List.length_map,len]
    exact Nat.add_le_add_right supply _
  have paid : TreeLegal (MultiOrder.W r + (xs.map real).length) (ys.map Amplify.output) :=
    TreeResearch.transfer Amplify.output (fun e => (NativeBranches.exact ..).mpr e)
      (fun _ => Nat.le_refl _) (relax h (Nat.le_trans ok clock))
  have play := DecimalExchange.join first paid (by
    intro U hu V hv cmp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    exact Marker.noList X b (compose (appears a ha) ((NativeBranches.exact ..).mpr cmp)))
  have cap := (peakSpec (MultiOrder.W r) high).2 _ play (by
    intro T hT
    rcases List.mem_append.mp hT with h1|h2
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h1
      exact degree (compose (Marker.star X) (appears a ha))
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp h2
      exact degree (CompilerMarkers.containsBar _ (b.map Amplify.data)))
  rw [List.length_append,List.length_map,List.length_map,len] at cap
  unfold v
  omega

private theorem sweep {r s m : Nat} (data : Fuel r s m) (d t : Nat)
    (fit : 4+12*d ≤ t) (money : t ≤ s+m) :
    s+m + (Cascade.finish d t - t) ≤ v r := by
  obtain ⟨ys,ok,_,len⟩ := Cascade.sweep d t fit
  rw [←len,Nat.add_sub_cancel_left]
  exact pay data ok money

private theorem general {r s m n : Nat} (data : Fuel r s m)
    (seed : n+3 < s) (low : 1 ≤ n) : estimate n s m ≤ v r := by
  have a := sweep data (Amplify.depth (s-3)) s (by unfold Amplify.depth; omega)
    (Nat.le_add_right s m)
  let d := Amplify.depth n
  obtain ⟨ys,ok,_,len⟩ := Amplify.construct d d
  have fits : 4+12*d+d ≤ s+m := by unfold d Amplify.depth; omega
  have b := pay data ok fits
  rw [len] at b
  have c := sweep data (Amplify.depth (s+m-3)) (s+m) (by unfold Amplify.depth; omega) (Nat.le_refl _)
  unfold estimate Bootstrap.noncomb
  unfold d at b
  omega

theorem highFloor (r : Nat) : floor ≤ v r :=
  general (n:=tower 250) (s:=S) (m:=gain) ⟨Bootstrap.funded r,marked⟩
    (Bootstrap.beats 19) (Nat.le_trans (by decide : 1 ≤ 250+2) (TowerResidues.grow 250))

theorem noncombFloor (r : Nat) : floor ≤ TREEn.u r := by
  rw [BinarySplit.endpoint]
  exact Nat.le_trans (highFloor r) (Nat.le_add_right ..)

theorem improves : Bootstrap.noncomb (tower 250) S < floor := by
  have pos : 0 < gain := Nat.lt_of_le_of_lt (Nat.zero_le _) gainLarge
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left pos) (le_max_left _ _)

#print axioms highFloor
#print axioms noncombFloor
#print axioms improves
end TreeThree.MarkerBound
