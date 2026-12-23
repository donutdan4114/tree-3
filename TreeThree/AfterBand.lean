import TreeThree.AfterBandStart

/-! A family of lower bounds on uppercase TREE(3). The input to every
member is the previous complete score, including the former one-colour
finish. Each repetition runs all ranks down to zero. -/
namespace TreeThree.AfterBand
open TreeResearch GlobalExchange GoucherRuns FundingTail Band
open Spine (N opening splitSlot firstSix sixLegal sixMem avoidSixSplit)
open NativeBranches (real)
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)

def Fits (d m : Nat) := N ≤ d ∧ 2*d+m+13 ≤ 8+f 6

noncomputable def countAt (d m : Nat) :=
  7 + f 6 + 2*weak (rounds d m) + 2*weak (sweep d (rounds d m))

variable {d m : Nat}

theorem colourAt (fit : Fits d m) : countAt d m + 1 ≤ W := by
  obtain ⟨rank,cost⟩ := fit
  have big := minimum
  have depth : d+4 ≤ prior := by omega
  obtain ⟨xs,ok,len,form⟩ := opening splitSlot rfl
  obtain ⟨ys,play,longer,after⟩ := finish (m:=m) (t:=8+xs.length) rank depth (by omega)
  have mapped : TreeLegal (8+xs.length) (ys.map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) play
  have post := DecimalExchange.join ok mapped (by
    intro S hs T ht cmp
    obtain ⟨a,b,pos,X,rfl⟩ := form S hs
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp ht
    exact avoidSplit pos (after U hu) ((NativeBranches.exact ..).mpr cmp))
  have full := DecimalExchange.join sixLegal
    (show TreeLegal (2+(firstSix.map real).length) (xs++ys.map real) from post) (by
      intro S hs T ht cmp
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hs
      rcases List.mem_append.mp ht with h|h
      · obtain ⟨a,b,_,X,rfl⟩ := form T h
        exact avoidSixSplit hP ((NativeBranches.exact ..).mpr cmp)
      · obtain ⟨U,hu,rfl⟩ := List.mem_map.mp h
        exact avoidSix hP (after U hu) ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 2 hasB).2 _ full (by
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp h
      exact GoucherPre.containsB (sixMem hP)
    rcases List.mem_append.mp h with h|h
    · obtain ⟨a,b,pos,X,rfl⟩ := form T h
      exact splitSlot.mark pos
    · obtain ⟨U,hu,rfl⟩ := List.mem_map.mp h
      exact (after U hu).mark)
  have six : (firstSix.map real).length = 6 := rfl
  rw [List.length_append,List.length_append,six,List.length_map] at cap
  unfold W countAt
  omega

theorem lowerAt (fit : Fits d m) : countAt d m + weak (countAt d m) ≤ TREE 3 := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  have cap := protect (fun _ => True)
  have col := colourAt fit
  have tail := FundingTail.peakMono (fun _ : Tree 1 => True) col
  unfold weak
  omega

private theorem last (g : Nat → Nat) (m x : Nat) :
    iterate g (m+1) x = g (iterate g m x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => exact ih _

theorem priorSize : 9 ≤ prior := by
  have low := minimum
  have n := startSize
  unfold N at n
  omega

theorem distanceAt (fit : Fits d m) :
    prior * 2^prior < iterate Spine.twos prior prior ∧
    iterate Spine.twos prior prior ≤ iterate (op d weak) prior prior ∧
    iterate (op d weak) prior prior ≤ iterate (sweep d) (m+2) prior ∧
    iterate (sweep d) (m+2) prior < countAt d m ∧
    countAt d m < countAt d m + weak (countAt d m) ∧
    countAt d m + weak (countAt d m) ≤ TREE 3 := by
  have low := priorSize
  have rank := fit.1
  have n := startSize
  have big := sweepGain d prior (by omega)
  have len := sweepMany d (m+1) _ (by omega : 2 ≤ sweep d prior)
  have long : sweep d prior ≤ iterate (sweep d) (m+2) prior := len
  have lastStep : iterate (sweep d) (m+2) prior = sweep d (rounds d m) :=
    last (sweep d) (m+1) prior
  have extra := weakGrow (sweep d (rounds d m))
  have final := weakGrow (countAt d m)
  exact ⟨Spine.doubling (by omega),towersLe (by omega) (by omega) _,
    (repeated _ _ (by omega)).trans long,by rw [lastStep]; unfold countAt; omega,
    by omega,lowerAt fit⟩

/-- The largest sweep rank allowed by this particular warmup. The
unused parity bit buys one more sweep whenever the slack is odd. -/
noncomputable def rank := (f 6-5)/2
noncomputable def spare := (f 6-5)%2
noncomputable def count := countAt rank spare

theorem fits : Fits rank spare := by
  have n := startSize
  unfold Fits rank spare N at *
  omega

theorem colour : count+1 ≤ W := colourAt fits

theorem lower : count + weak count ≤ TREE 3 := lowerAt fits

theorem distance :
    prior * 2^prior < iterate Spine.twos prior prior ∧
    iterate Spine.twos prior prior ≤ iterate (op rank weak) prior prior ∧
    iterate (op rank weak) prior prior ≤ iterate (sweep rank) (spare+2) prior ∧
    iterate (sweep rank) (spare+2) prior < count ∧
    count < count + weak count ∧ count + weak count ≤ TREE 3 :=
  distanceAt fits

theorem comparison :
    BandTail.count + weak BandTail.count < count + weak count ∧ count + weak count ≤ TREE 3 := by
  obtain ⟨a,b,c,d,e,h⟩ := distance
  have le : prior ≤ prior * 2^prior := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  exact ⟨le.trans_lt (a.trans_le (b.trans (c.trans (d.le.trans e.le)))),h⟩

/-- An alternative setting reserves N extra runs of the full sweep. -/
theorem many :
    iterate (sweep N) (N+2) prior < countAt N N ∧
    countAt N N + weak (countAt N N) ≤ TREE 3 := by
  have n := startSize
  have fit : Fits N N := ⟨Nat.le_refl _,by unfold N at *; omega⟩
  obtain ⟨_,_,_,a,_,b⟩ := distanceAt fit
  exact ⟨a,b⟩

#print axioms lowerAt
#print axioms lower
#print axioms comparison
#print axioms distance
#print axioms many
end TreeThree.AfterBand
