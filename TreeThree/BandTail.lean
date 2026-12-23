import TreeThree.BandBound

/-! The sweep pays for a single-band countdown and then a further
countdown on the bottom body. Their lengths include every earlier
coloured stage, leaving the all-green game available at the end. -/
namespace TreeThree.BandTail
open TreeResearch GlobalExchange GoucherRuns FundingTail Band
open Spine (N opening splitSlot firstSix sixLegal sixMem avoidSixSplit)
open NativeBranches (real Enters)
open FundingShapes (Bi)
open FriedmanOrderBridge (TREE)
open MarkerGrowth (iterate)

/-- Retain the length of the initial pair as well as the final pair.
Each tree still has two occurrences of some rank, which may vary. -/
theorem reserved (d x t : Nat) (lo : 9 ≤ x) (rank : d ≤ x) (fit : 2*x+4*d+8 ≤ t) :
    Play (fun S => (∃ r, Stack Bottom d r S) ∧ ∃ j, Stack Bottom j 2 S) t
      (2*sweep d x + (if d=0 then 0 else 2*twiceRank d x)) := by
  induction d generalizing x t with
  | zero =>
    exact (Band.pair 0 x t lo rank fit).weaken (fun hs => ⟨⟨2,hs⟩,⟨0,hs⟩⟩) (Nat.le_refl _)
  | succ d ih =>
    obtain ⟨xs,ok,len,form⟩ := Band.pair (d+1) x t lo rank fit
    have rise := stepRise (d+1) x (by omega)
    obtain ⟨ys,good,long,after⟩ :=
      ih (twiceRank (d+1) x) (t+xs.length) (by omega) (by omega) (by omega)
    have later : ∀ S ∈ ys, Stack Bottom (d+1) 0 S := by
      intro S hs
      obtain ⟨r,a⟩ := (after S hs).1
      exact expand (A:=Bottom) (r:=0) a
    have full := DecimalExchange.join ok good (by
      intro S hs T ht cmp
      have := order bottomGood (form S hs) (later T ht) cmp
      omega)
    refine ⟨_,full,by rw [List.length_append,sweep,if_neg (by omega)]; omega,?_⟩
    intro S hs
    rcases List.mem_append.mp hs with h|h
    · exact ⟨⟨2,form S h⟩,⟨d+1,form S h⟩⟩
    · exact ⟨⟨0,later S h⟩,(after S h).2⟩

/-- At rank zero the base game already works with x+4 vertices.
The counter therefore requires only m+1 additional vertices. -/
theorem singles (m x t : Nat) (fit : x+4+m+1 ≤ t) :
    Play (Heads Bottom 0 0 m) t (2*iterate weak (m+1) x) := by
  induction m generalizing x t with
  | zero =>
    have a := bottomPlay x (t-1) (by omega)
    exact single bottomGood (a.weaken Stack.base (Nat.le_refl _)) (by omega)
  | succ m ih =>
    have a := bottomPlay x (t-(2*0+m+2)) (by omega)
    have b := ih (weak x) (t+2*weak x) (by omega)
    have joined := push bottomGood (by omega) (a.weaken Stack.base (Nat.le_refl _)) b
    exact joined.weaken (fun h => h) (Nat.le_add_left _ _)

private theorem small {S : Bi} (h : Stack Bottom 0 1 S) (j : Nat) :
    ∃ r, r ≤ 1 ∧ Stack Bottom j r S := by
  induction j with
  | zero => exact ⟨1,Nat.le_refl _,h⟩
  | succ j ih =>
    obtain ⟨_,_,step⟩ := ih
    exact ⟨0,Nat.zero_le _,expand (A:=Bottom) (r:=0) step⟩

noncomputable def M := twiceRank N N
noncomputable def I := iterate weak (M+1) Band.count
noncomputable def count := Band.count + 2*M + 2*I + iterate weak I I

theorem reserveSize : 9 ≤ M :=
  startSize.trans (stepRise N N (by have := startSize; omega))

theorem first : weak Band.count + M ≤ I :=
  iterGrow weak weakGrow M (weak Band.count)

theorem extra : Band.count + weak Band.count ≤ count := by
  have := first
  unfold count
  omega

theorem second : I + weak I ≤ count := by
  have := reserveSize
  have := first
  obtain ⟨n,e⟩ : ∃ n, I = n+1 := ⟨I-1,by omega⟩
  have low : weak I + n ≤ iterate weak I I := by
    conv => rhs; arg 2; rw [e]
    exact iterGrow weak weakGrow n (weak I)
  unfold count
  omega

private def Raised (S : Bi) := ∃ j r, 0 < r ∧ Stack Bottom j r S

private theorem prefixPlay (t : Nat) (fit : 8+f 6 ≤ t) :
    Play Raised t (2*sweep N N + 2*M + 2*I) := by
  have h := reserved N N t startSize (Nat.le_refl _) (by unfold N; omega)
  rw [if_neg (by have := startSize; omega : ¬ N=0)] at h
  obtain ⟨xs,ok,len,form⟩ := h
  change 2*sweep N N + 2*M ≤ xs.length at len
  have room := reserveSize
  have hs := singles M Band.count (t+xs.length) (by unfold Band.count; omega)
  obtain ⟨ys,good,long,after⟩ := hs.top (Nat.le_refl _)
  have one : ∀ T ∈ ys, Stack Bottom 0 1 T := fun T ht => includeTop (after T ht)
  have full := DecimalExchange.join ok good (by
    intro S hS T hT cmp
    obtain ⟨j,s⟩ := (form S hS).2
    obtain ⟨r,low,u⟩ := small (one T hT) j
    have := order bottomGood s u cmp
    omega)
  change 2*I ≤ ys.length at long
  refine ⟨_,full,by rw [List.length_append]; omega,?_⟩
  intro S hS
  rcases List.mem_append.mp hS with a|b
  · obtain ⟨j,s⟩ := (form S a).2
    exact ⟨j,2,by decide,s⟩
  · exact ⟨0,1,by decide,one S b⟩

/-- After the counter reaches zero, remove the last band. The next
game may use I blue arms and a one-colour input of I simultaneously. -/
theorem finish (t : Nat) (fit : 8+f 6 ≤ t) :
    ∃ xs, TreeLegal t xs ∧ count ≤ 7+f 6+xs.length ∧
      ∀ T ∈ xs, ∃ U, Line U ∧ T = real U := by
  obtain ⟨xs,ok,len,form⟩ := prefixPlay t fit
  have lo := reserveSize
  have big := first
  obtain ⟨ys,good,long,after⟩ := inner GoucherStart.shallow 0 I (t+xs.length) I
    (by omega) (by change 1+2*0+I+I+1 ≤ _; omega)
  have mapped : TreeLegal t (xs.map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) ok
  have bottom : ∀ T ∈ ys, ∃ U, Bottom U ∧ T = real U := by
    intro T ht
    obtain ⟨b,pos,_,X,rfl⟩ := after T ht
    exact ⟨_,⟨b,X,by omega,rfl⟩,rfl⟩
  rw [← List.length_map (f:=real)] at good
  have full := DecimalExchange.join mapped good (by
    intro S hs T ht cmp
    obtain ⟨X,hx,rfl⟩ := List.mem_map.mp hs
    obtain ⟨j,r,pos,h⟩ := form X hx
    obtain ⟨Y,hy,rfl⟩ := bottom T ht
    have := order bottomGood h (.base hy) ((NativeBranches.exact ..).mpr cmp)
    omega)
  refine ⟨_,full,?_,?_⟩
  · rw [List.length_append,List.length_map]
    unfold count Band.count
    omega
  · intro T ht
    rcases List.mem_append.mp ht with a|b
    · obtain ⟨S,hs,rfl⟩ := List.mem_map.mp a
      obtain ⟨_,_,_,h⟩ := form S hs
      exact ⟨S,Stack.line bottomGood h,rfl⟩
    · obtain ⟨S,hs,rfl⟩ := bottom T b
      exact ⟨S,bottomGood.1 hs,rfl⟩

theorem colour : count+1 ≤ W := by
  obtain ⟨xs,ok,len,form⟩ := opening splitSlot rfl
  obtain ⟨ys,play,longer,after⟩ := finish (8+xs.length) (by omega)
  have post := DecimalExchange.join ok play (by
    intro S hs T ht cmp
    obtain ⟨a,b,pos,X,rfl⟩ := form S hs
    obtain ⟨U,h,rfl⟩ := after T ht
    exact avoidSplit pos h ((NativeBranches.exact ..).mpr cmp))
  have full := DecimalExchange.join sixLegal
    (show TreeLegal (2+(firstSix.map real).length) (xs++ys) from post) (by
      intro S hs T ht cmp
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hs
      rcases List.mem_append.mp ht with h|h
      · obtain ⟨a,b,_,X,rfl⟩ := form T h
        exact avoidSixSplit hP ((NativeBranches.exact ..).mpr cmp)
      · obtain ⟨U,shape,rfl⟩ := after T h
        exact avoidSix hP shape ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 2 hasB).2 _ full (by
    intro T ht
    rcases List.mem_append.mp ht with h|h
    · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp h
      exact GoucherPre.containsB (sixMem hP)
    rcases List.mem_append.mp h with h|h
    · obtain ⟨a,b,pos,X,rfl⟩ := form T h
      exact splitSlot.mark pos
    · obtain ⟨U,shape,rfl⟩ := after T h
      exact shape.mark)
  have six : (firstSix.map real).length = 6 := rfl
  rw [List.length_append,List.length_append,six] at cap
  unfold W
  omega

theorem lower : count + weak count ≤ TREE 3 := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  have cap := protect (fun _ => True)
  have tail := FundingTail.peakMono (fun _ : Tree 1 => True) colour
  have room := colour
  unfold weak
  omega

theorem comparison :
    Band.count + weak Band.count < count + weak count ∧ count + weak count ≤ TREE 3 := by
  have := weakGrow count
  exact ⟨by have := extra; omega,lower⟩

/-- The three-fork comb layer reaches a tower of height at least x.
The zero-fork layer doubles the clock so the initial x+1 turns can
be subtracted without losing that tower. -/
theorem weakTower (x : Nat) (hx : 12 ≤ x) : Spine.twos x ≤ weak x := by
  have low := Bound.ack_double (m:=5) (by decide) (x-8)
  have tower : Spine.twos x ≤ CombReplay.tower x := by
    clear hx low
    induction x with
    | zero => exact (by decide : 1 ≤ 2)
    | succ x ih => exact Nat.pow_le_pow_right (by decide : 0 < 2) ih
  have three : Spine.twos x ≤ Layers.step 3 (x+1) := by
    rw [Layers.step, if_neg (by omega), if_neg (by omega)]
    change _ ≤ Bound.ack 5 (x+1-8)+7
    rw [show x+1-8 = (x-8)+1 by omega, Bound.ack_succ_succ]
    change _ ≤ Bound.ack 4 (Bound.ack 5 (x-8)) + 7
    have h := Bound.ack_mono_right 4 (show x-2 ≤ Bound.ack 5 (x-8) by omega)
    have eq := Bound.ack_four (x-2)
    rw [show x-2+2=x by omega] at eq
    omega
  obtain ⟨xs,ok,_,len⟩ := Layers.blocks 0 4 (x+1)
  have cap := (peakSpec (x+1) (fun _ : Tree 1 => True)).2 _ ok (fun _ _ => trivial)
  rw [List.length_map] at cap
  rw [Layers.run,MarkerGrowth.stepZero] at len
  have base := Layers.step_advances 3 (x+1)
  have a := Layers.step_advances 2 (Layers.step 3 (x+1))
  have b := Layers.step_advances 1 (Layers.step 2 (Layers.step 3 (x+1)))
  change x+1+xs.length = 2*Layers.step 1 (Layers.step 2 (Layers.step 3 (x+1))) at len
  unfold weak
  omega

private theorem repeatTowers {x y m n : Nat} (size : 12 ≤ x) (le : x ≤ y) (steps : m ≤ n) :
    iterate Spine.twos m x ≤ iterate weak n y := by
  induction m generalizing n x y with
  | zero => exact le.trans ((Nat.le_add_right y n).trans (iterGrow weak weakGrow n y))
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iterate,iterate]
      exact ih (size.trans (Spine.taller _).le) ((weakTower x size).trans (Spine.mono 0 le))
        (Nat.le_of_succ_le_succ steps)

noncomputable def prior := Band.count + weak Band.count

theorem room : 12 ≤ prior ∧ prior ≤ I := by
  have size := reserveSize
  have high : M ≤ sweep N N := sweep_ge N N (by have := startSize; omega)
  have big : 12 ≤ Band.count := by unfold Band.count; omega
  have rise := weakGrow Band.count
  have gain := Spine.four (weak Band.count) (by omega)
  obtain ⟨k,eq⟩ : ∃ k, M = k+1 := ⟨M-1,by omega⟩
  have low : weak (weak Band.count) + k ≤ I := by
    unfold I
    rw [eq]
    exact iterGrow weak weakGrow k (weak (weak Band.count))
  unfold prior
  omega

/-- Starting with the preceding score, build a tower of twos whose
height is the current number, once per move of the preceding score.
All these iterations fit within the final bottom-body countdown. -/
theorem distance :
    prior * 2^prior < iterate Spine.twos prior prior ∧
    iterate Spine.twos prior prior < count ∧ count < count + weak count ∧
    count + weak count ≤ TREE 3 := by
  obtain ⟨size,le⟩ := room
  have far := repeatTowers size le le
  have rise := weakGrow count
  exact ⟨Spine.doubling (by omega),by unfold count; omega,by omega,lower⟩

#print axioms weakTower
#print axioms distance
#print axioms reserved
#print axioms singles
#print axioms extra
#print axioms second
#print axioms finish
#print axioms colour
#print axioms lower
#print axioms comparison
end TreeThree.BandTail
