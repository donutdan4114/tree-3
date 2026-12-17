import TreeThree.Cascade

/-! Use the protected end of the two-colour opening for a complete
one-colour construction. The leaf-marked prefix reserves every such
history with one extra root. -/
namespace TreeThree.Bootstrap
open TreeResearch GlobalExchange FundingTail FundingShapes NativeBranches
open NativeComb (Mono)
open Cascade Layers
open CombReplay (tower)

noncomputable def paint (x : Mono) := real (wrap x)

private theorem mass (x : Mono) : (paint x).n = (real x).n + 1 := by
  change (wrap x).nodes.length = x.nodes.length + 1
  simp [wrap,unary,graft,childAddresses,List.finRange,List.ofFn_succ,pureC,Nat.add_comm]

private theorem lift {t : Nat} {xs : List Mono} (ok : TreeLegal t (xs.map real)) :
    TreeLegal (t+1) (xs.map paint) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨by rw [mass]; exact Nat.succ_le_succ ok.1,?_,ih ok.2.2⟩
    intro Y hy e
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp hy
    exact ok.2.1 (real y) (List.mem_map.mpr ⟨y,h,rfl⟩)
      ((NativeBranches.exact ..).mp ((wrapOrder ..).mp ((NativeBranches.exact ..).mpr e)))

/-- Extend the 253 initial terms of Funding.witness by an arbitrary
one-colour sequence. Every term still has at least one B vertex. -/
theorem restart {xs : List Mono} (ok : TreeLegal 254 (xs.map real)) :
    255+xs.length ≤ FundingTail.W := by
  obtain ⟨paths,valid,count,form⟩ := FundingPaths.schedule
  have six := FundingOpening.length
  have first := DecimalExchange.join FundingOpening.legal
    (show TreeLegal (2+FundingOpening.pref.length) paths by simpa [six] using valid) (by
      intro T hT P hP
      obtain ⟨a,b,rfl⟩ := form P hP
      exact FundingOpening.avoidsMarked hT a b)
  let pre := FundingOpening.pref ++ paths
  have len : pre.length = 253 := by simp [pre,six,count]
  have post : TreeLegal (2+pre.length) (xs.map paint) := by
    rw [len]
    exact lift ok
  have joined := DecimalExchange.join first post (by
    intro T hT U hU
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hU
    rcases List.mem_append.mp hT with h|h
    · exact FundingOpening.avoidsWrap h x
    · obtain ⟨a,b,rfl⟩ := form T h
      exact FundingPaths.markedVsWrap a b x)
  have cap := (peakSpec 2 hasB).2 (pre++xs.map paint) joined (by
    intro T hT
    rcases List.mem_append.mp hT with h|h
    · rcases List.mem_append.mp h with h|h
      · exact FundingOpening.containsB h
      · obtain ⟨a,b,rfl⟩ := form T h
        exact FundingPaths.markedContains a b
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact markedRoot x)
  rw [List.length_append,len,List.length_map] at cap
  unfold FundingTail.W
  omega

def initial (d : Nat) := close (finish d 254) + 1

theorem startAt (d r : Nat) (h : 4+12*d ≤ 254) : initial d ≤ MultiOrder.W r := by
  obtain ⟨xs,ok,len⟩ := full d 254 h
  have bound := (restart ok).trans (MultiOrder.funded r)
  unfold initial
  rw [←len]
  omega

private theorem towerStep (n : Nat) : tower n < tower (n+1) :=
  Nat.lt_two_pow_self

private theorem surpass {n t : Nat} (ht : n+6 ≤ t) : tower (n+1)+3 < close t+1 := by
  have big : 3 ≤ top t+1 := by unfold top; omega
  have two : step 2 (n+6) = tower (n+2) + 2 := by
    rw [step, if_neg (by omega), if_neg (by omega),show n+6-(2*2+2)=n by omega]
    change TreeThree.Bound.ack 4 n + 5 = tower (n+2)+2
    rw [←TreeThree.Bound.ack_four]
  have strict : tower (n+1) < tower (n+2) := towerStep (n+1)
  have a := step_mono 2 ht
  have b := step_advances 1 (step 2 t)
  have c := step_advances 0 (step 1 (step 2 t))
  have d : step 0 (step 1 (step 2 t)) ≤ close t := run_more 0 t big
  omega

private theorem rise {n t : Nat} (pos : 1 ≤ n) (ht : n+5 ≤ t) : tower n+3 < close t+1 := by
  cases n with
  | zero => omega
  | succ n => exact surpass (n:=n) (by omega)

theorem beats (d : Nat) : tower 250+3 < initial d :=
  rise (n:=250) (by decide) (advances d 254)

theorem funded (r : Nat) : initial 19 ≤ MultiOrder.W r :=
  startAt 19 r (by decide)

/-- Either start a new cascade at the stronger clock or reuse the full
length of the old construction after that clock. -/
def noncomb (n s : Nat) :=
  max (finish (Amplify.depth (s-3)) s)
    (s + Amplify.length (Amplify.depth n) (Amplify.depth n))

theorem floor_at {n s r : Nat} (cash : s ≤ MultiOrder.W r) (large : 1 ≤ n)
    (seed : n+3 ≤ s) : noncomb n s ≤ TREEn.u r := by
  apply max_le
  · exact Cascade.gain (by unfold Amplify.depth; omega) cash
  · exact Nat.le_trans (Nat.add_le_add_right cash _) (Amplify.gain r _ _
      (by unfold Amplify.depth; omega))

theorem improves_at {n s : Nat} (h : n+3 < s) :
    Amplify.bound n < noncomb n s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right h _) (le_max_right _ _)

theorem floor (r : Nat) : noncomb (tower 250) (initial 19) ≤ TREEn.u r :=
  floor_at (funded r) (Nat.le_trans (by decide : 1 ≤ 250+2) (TowerResidues.grow 250))
    (beats 19).le

theorem improves : Amplify.bound (tower 250) < noncomb (tower 250) (initial 19) :=
  improves_at (beats 19)

#print axioms floor
#print axioms improves
end TreeThree.Bootstrap
