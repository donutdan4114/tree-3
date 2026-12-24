import TreeThree.UpperShiftSafe

/-! Each turn of the Low game starts a complete independent Safe
game in the second coordinate. Spending one vertex on the next
Low turn lowers the available gain from each block by one. -/
namespace TreeThree.UpperShift
open TreeResearch GlobalExchange Upper ExtraCap
open SafeBound (base)
open SafeGrowth (gain Low)
open MarkerGrowth (iterate)
open DGoal (Safe)

noncomputable def pay (s : Nat) := max
  (iterate gain ((s-8)/3) base)
  (iterate (Hyper.op base base gain) ((s-8)/HyperBound.cost base) base)
noncomputable def step (s : Nat) := s + pay s - 1

theorem enough (s : Nat) : base ≤ pay s := by
  have h := GoucherRuns.iterGrow gain SafeGrowth.rise ((s-8)/3) base
  exact (show base ≤ iterate gain ((s-8)/3) base by omega).trans (Nat.le_max_left _ _)

theorem rise (s : Nat) : s < step s := by
  have := SafeBound.large.trans (enough s)
  unfold step
  omega

theorem funded {s : Nat} (lo : 8 ≤ s) : pay s ≤ peak s Safe := by
  have h : base ≤ peak 8 Safe := SafeGrowth.start SafeSeed.seed
  apply Nat.max_le.mpr
  constructor
  · apply (SafeGrowth.repeatGain (by have := SafeBound.large; omega : 0 < base) h _).trans
    exact FundingTail.peakMono _ (by omega)
  apply (Hyper.global SafeBound.large SafeSeed.seed (Nat.le_refl _) _).trans
  apply FundingTail.peakMono
  change 8 + HyperBound.cost base * ((s-8)/HyperBound.cost base) ≤ s
  have := Nat.mul_div_le (s-8) (HyperBound.cost base)
  omega

variable {a : Code} (p : Pool a 4)
noncomputable def pair (X Y : Small.Bi) : Two := (bud (p.emit X),p.emit Y)

theorem pairGood {X Y} (x : Low X) (y : Safe Y) : allowed a (p.tag 3) (pair p X Y) :=
  ⟨(protect p x.1).bud.good,⟨[_],rfl⟩,(protect p y).good⟩

theorem paidSecond {X s t} (x : Low X) {ys : List Small.Bi} (ok : TreeLegal s ys)
    (all : ∀ Y∈ys, Safe Y) (fit : X.n+1+s ≤ t) : Legal rel fee t (ys.map (pair p X)) := by
  induction ys generalizing s t with
  | nil => trivial
  | cons Y ys ih =>
    have y := all Y (.head _)
    refine ⟨?_,?_,ih ok.2.2 (fun _ m => all _ (.tail _ m)) (by omega)⟩
    · change cost (bud (p.emit X)) + cost (p.emit Y) ≤ t
      rw [budCost]
      exact (Nat.add_le_add (Nat.add_le_add_right (small p x.1) _)
        ((small p y).trans ok.1)).trans fit
    intro w m e
    obtain ⟨Z,k,rfl⟩ := List.mem_map.mp m
    exact ok.2.1 _ k (reflect p y (all _ (.tail _ k)) e.2)

theorem blocks {xs : List Small.Bi} {m s t : Nat} (leg : TreeLegal m xs)
    (all : ∀ X∈xs, Low X) (lo : 8 ≤ s) (fit : m+1+s ≤ t) :
    ∃ ws, Legal rel fee t ws ∧ ws.length + s = iterate step xs.length s + xs.length ∧
      ∀ w∈ws, ∃ X∈xs, ∃ Y, Safe Y ∧ w = pair p X Y := by
  induction xs generalizing m s t with
  | nil => exact ⟨[],trivial,by simp [iterate],by simp⟩
  | cons X xs ih =>
    have x := all X (.head _)
    obtain ⟨ys,play,ok,n⟩ := exactPeak (funded lo)
    let first := ys.map (pair p X)
    have pre : Legal rel fee t first := paidSecond p x play ok (by have := leg.1; omega)
    have len : first.length = pay s := (List.length_map _).trans n
    obtain ⟨ws,post,sz,each⟩ := ih (t:=t+first.length) leg.2.2
      (fun _ k => all _ (.tail _ k)) (lo.trans (rise s).le) (by unfold step; omega)
    have both := DecimalExchange.join pre post (by
      intro w m u k e
      obtain ⟨Y,_,rfl⟩ := List.mem_map.mp m
      obtain ⟨Z,j,V,_,rfl⟩ := each _ k
      exact leg.2.1 Z j (reflect p x.1 (all _ (.tail _ j)).1 (cancel (protect p x.1).1 e.1)))
    refine ⟨first++ws,both,?_,?_⟩
    · rw [List.length_append,List.length_cons,iterate]
      have eq : step s + 1 = s + pay s := by unfold step; omega
      omega
    intro w k
    rcases List.mem_append.mp k with m|m
    · obtain ⟨Y,j,rfl⟩ := List.mem_map.mp m
      exact ⟨X,.head _,Y,ok Y j,rfl⟩
    obtain ⟨Z,j,V,v,rfl⟩ := each w m
    exact ⟨Z,.tail _ j,V,v,rfl⟩

noncomputable def count := iterate step base 8 + base + 2

theorem paid : Paid a (p.tag 3) count := by
  obtain ⟨xs,ok,all,len⟩ := exactPeak (n:=base) SafeSeed.seed
  obtain ⟨ws,post,sz,each⟩ := blocks p (t:=17) ok all (Nat.le_refl 8) (by decide)
  have both := DecimalExchange.join (warmLeg p) post (by
    intro w m u k e
    obtain ⟨X,j,Y,_,rfl⟩ := each u k
    exact warmAvoid p (all _ j) m e.1)
  refine ⟨warm p ++ ws,both,?_,?_⟩
  · intro w k
    rcases List.mem_append.mp k with m|m
    · exact warmGood p m
    obtain ⟨X,j,Y,y,rfl⟩ := each w m
    exact pairGood p (all _ j) y
  rw [List.length_append,warmSize]
  rw [len] at sz
  unfold count
  omega

#print axioms funded
#print axioms blocks
#print axioms paid
end TreeThree.UpperShift
