import TreeThree.BandRank
import TreeThree.BandCompare

/-! Use two occurrences of each largest available rank. Abandoning the
rank altogether then frees all lower ranks for a fresh construction. -/
namespace TreeThree.Band
open TreeResearch GlobalExchange GoucherRuns FundingTail
open Spine (N opening splitSlot firstSix sixLegal sixMem avoidSixSplit)
open NativeBranches (real)
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)

noncomputable def sweep : Nat → Nat → Nat
  | 0, x => twiceRank 0 x
  | d+1, x => sweep d (twiceRank (d+1) x)

theorem pair (d x t : Nat) (lo : 9 ≤ x) (rank : d ≤ x)
    (fit : 2*x+4*d+8 ≤ t) : Play (Stack Bottom d 2) t (2*twiceRank d x) := by
  have e := engine lo rank (start x) 2
  exact (e.main x t (Nat.le_refl _) (by omega)).weaken includeTop (Nat.le_refl _)

/-- When rank d+1 is dropped, every later tree has zero occurrences of
that rank. The comparison theorem excludes every cross-block embedding. -/
theorem descend (d x t : Nat) (lo : 9 ≤ x) (rank : d ≤ x) (fit : 2*x+4*d+8 ≤ t) :
    Play (fun S => ∃ r, Stack Bottom d r S) t (2*sweep d x) := by
  induction d generalizing x t with
  | zero =>
    exact (pair 0 x t lo rank fit).weaken (fun hs => ⟨2,hs⟩) (Nat.le_refl _)
  | succ d ih =>
    obtain ⟨xs,ok,len,form⟩ := pair (d+1) x t lo rank fit
    have rise := stepRise (d+1) x (by omega)
    obtain ⟨ys,good,long,after⟩ :=
      ih (twiceRank (d+1) x) (t+xs.length) (by omega) (by omega) (by omega)
    have later : ∀ S ∈ ys, Stack Bottom (d+1) 0 S := by
      intro S hs
      obtain ⟨r,a⟩ := after S hs
      exact expand (A:=Bottom) (r:=0) a
    have full := DecimalExchange.join ok good (by
      intro S hs T ht cmp
      have := order bottomGood (form S hs) (later T ht) cmp
      omega)
    refine ⟨_,full,by rw [List.length_append,sweep]; omega,?_⟩
    intro S hs
    rcases List.mem_append.mp hs with h|h
    · exact ⟨2,form S h⟩
    · exact ⟨0,later S h⟩

theorem startSize : 9 ≤ N := (weakGrow 8).trans_le Spine.seed

theorem finish (t : Nat) (fit : 8+f 6 ≤ t) :
    Play Line t (2*sweep N N) :=
  (descend N N t startSize (Nat.le_refl _) (by unfold N; omega)).weaken
    (fun h => Stack.line bottomGood h.choose_spec) (Nat.le_refl _)

noncomputable def count := 7 + f 6 + 2*sweep N N

theorem colour : count+1 ≤ W := by
  obtain ⟨xs,ok,len,form⟩ := opening splitSlot rfl
  obtain ⟨ys,play,longer,after⟩ := finish (8+xs.length) (by omega)
  have mapped : TreeLegal (8+xs.length) (ys.map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) play
  have post := DecimalExchange.join ok mapped (by
    intro S hs T ht cmp
    obtain ⟨a,b,pos,X,rfl⟩ := form S hs
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
    have h := after U hu
    exact avoidSplit pos h ((NativeBranches.exact ..).mpr cmp))
  have full := DecimalExchange.join sixLegal
    (show TreeLegal (2+(firstSix.map real).length) (xs++ys.map real) from post) (by
      intro S hs T ht cmp
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hs
      rcases List.mem_append.mp ht with h|h
      · obtain ⟨a,b,_,X,rfl⟩ := form T h
        exact avoidSixSplit hP ((NativeBranches.exact ..).mpr cmp)
      · obtain ⟨U,hu,rfl⟩ := List.mem_map.mp h
        have shape := after U hu
        exact avoidSix hP shape ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 2 hasB).2 _ full (by
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp h
      exact GoucherPre.containsB (sixMem hP)
    rcases List.mem_append.mp h with h|h
    · obtain ⟨a,b,pos,X,rfl⟩ := form T h
      exact splitSlot.mark pos
    · obtain ⟨U,hu,rfl⟩ := List.mem_map.mp h
      have shape := after U hu
      exact shape.mark)
  have six : (firstSix.map real).length = 6 := rfl
  rw [List.length_append,List.length_append,six,List.length_map] at cap
  unfold W count
  omega

theorem lower : count + weak count ≤ TREE 3 := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  have cap := protect (fun _ => True)
  have tail := FundingTail.peakMono (fun _ : Tree 1 => True) colour
  have room := colour
  unfold weak
  omega

theorem sweep_ge (d x : Nat) (hx : 1 ≤ x) : twiceRank d x ≤ sweep d x := by
  induction d generalizing x with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have pos := hx.trans (stepRise (d+1) x hx)
    exact (stepRise d _ pos).trans (ih _ pos)

noncomputable def prior := Segment.count + weak Segment.count

/-- Already the second rank used in the sweep covers as many iterations
of its transformation on numbers as the complete preceding score. -/
theorem gap : prior < op N weak N ∧ op N weak N ≤ twiceRank N N ∧
    iterate (op (N-1) weak) prior prior ≤ sweep N N ∧
    sweep N N < count + weak count ∧ count + weak count ≤ TREE 3 := by
  have n := startSize
  have first := stepLe N N (by omega)
  have big : prior < twiceRank N N := beatsSegment.trans_le first
  have p := stepRise N N (by omega)
  have second := repeatLe (d:=N-1) (by omega : 1 ≤ twiceRank N N) big.le
  have drop : sweep N N = sweep (N-1) (twiceRank N N) := by
    generalize N = m at *
    cases m with
    | zero => omega
    | succ m => rfl
  refine ⟨beatsSegment,first,?_,by unfold count; omega,lower⟩
  rw [drop]
  exact second.trans (sweep_ge _ _ (by omega))

theorem comparison :
    Spine.count + weak Spine.count < prior ∧ prior < count + weak count ∧
    count + weak count ≤ TREE 3 := by
  obtain ⟨a,b,c,_⟩ := Segment.comparison
  have n := startSize
  have first := stepLe N N (by omega)
  have big : prior < sweep N N := (beatsSegment.trans_le first).trans_le (sweep_ge _ _ (by omega))
  exact ⟨(a.trans_le b).trans c,by unfold count; omega,lower⟩

/-- Even using the intermediate score as both the first height and
the number of tower constructions still falls short of the new bound. -/
theorem distance :
    prior * 2^prior < iterate Spine.twos prior prior ∧
    iterate Spine.twos prior prior < count + weak count ∧ count + weak count ≤ TREE 3 := by
  have size : 3 ≤ prior := by unfold prior Segment.count; omega
  have n := startSize
  obtain ⟨_,_,a,b,c⟩ := gap
  exact ⟨Spine.doubling (by omega), (towersLe (by omega) size _).trans_lt (a.trans_lt b), c⟩

#print axioms distance
#print axioms descend
#print axioms finish
#print axioms colour
#print axioms lower
#print axioms gap
#print axioms comparison
end TreeThree.Band
