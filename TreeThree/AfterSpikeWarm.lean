import TreeThree.InsideLength

/-! Once the spike pair has been played, reserve the two larger
grafts for separation from later mixed images. Removing the final
payload makes every variable arm strictly larger than the spike. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node chain chainSize bush bushSize edge up)
open StarWarm (A B leaves noSmall smallNo)
open StrictSeeds (spike)
open Inside (m0 m1 Rest markerSizes)
open InsideWarm (markers exclusions warm wideSize markedWide wideBig)
open UnaryWarm (bSize cost3)
open QuadPhase (Trio Match Play cost)
open PairStart (Big row)
open OneSpare (two)
variable {n : Nat} {T V W : Tree 1} {x : Trio}

def WarmArm (n : Nat) (W : Tree 1) :=
  E (spike n) W ∧ n+5 < W.n ∧ ∃ f : Fin (n+2) → Tree 1, W = node f

def WarmRow (n : Nat) (x : Trio) :=
  x = row (n+1) (spike n) (m0 n) ∨ x = row (n+1) (m0 n) (m0 n) ∨
    ∃ W, x = row (n+1) (m1 n) W ∧ WarmArm n W

/-- The terminal term is the only possible two-vertex payload.
Every earlier payload would otherwise enter it. -/
theorem strictPayload :
    ∃ us : List (Tree 1), TreeLegal 7 us ∧ 2^(1000*Trio.initial) ≤ us.length+1 ∧
      ∀ T ∈ us, 3 ≤ T.n ∧ ¬ E (bush 7) T := by
  obtain ⟨us,p,len,ad⟩ := StarWarm.payload
  have ne : us ≠ [] := by
    intro z
    have pos : 0 < 2^(1000*Trio.initial) := Nat.pow_pos (by decide)
    rw [z,List.length_nil] at len
    omega
  obtain ⟨vs,V,rfl⟩ : ∃ vs V, us = vs ++ [V] :=
    ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
  obtain ⟨ok,_,cross⟩ := splitLegal p
  refine ⟨vs,ok,by simpa only [List.length_append,List.length_singleton] using len,?_⟩
  intro T m
  obtain ⟨l,r⟩ := ad _ (List.mem_append_left _ m)
  refine ⟨?_,r⟩
  by_contra! lt
  have a := TrioNext.reverse (edge l) (by rw [chainSize]; omega)
  have b := edge (ad V (List.mem_append_right _ (.head _))).1
  exact cross _ m V (.head _) (ProfileTrees.law.trans a b)

private theorem initialArm (h : T ∈ warm n) : WarmArm (n+1) T := by
  simp only [warm,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨StrictSeeds.extendsSpike _,by rw [StrictSeeds.tripleSize]; omega,_,rfl⟩
  all_goals
    refine ⟨markedWide _ (by simp) (by simp),?_,_,rfl⟩
    simp only [wideSize,chainSize,bushSize]
    omega

theorem warmVariables (hn : 5 ≤ n) :
    ∃ us : List (Tree 1), TreeLegal (n+6) us ∧ 2^(1000*Trio.initial) ≤ us.length ∧
      ∀ W ∈ us, Big (n+1) W ∧ WarmArm n W := by
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  obtain ⟨vs,p,len,low⟩ := strictPayload
  have miss (V) (m : V ∈ vs) : ¬ E (A (j+2)) V := fun e =>
    (low V m).2 (ProfileTrees.law.trans (StarWarm.more (by omega : 7 ≤ j+3)) e)
  have tail := OneSpare.twoPlay (j+1) p (fun V m => (by have := (low V m).1; omega))
  refine ⟨warm j ++ vs.map (two (j+1)),?_,?_,?_⟩
  · apply DecimalExchange.join (InsideWarm.warmPlay (by omega))
    · exact tail
    intro T a U b
    obtain ⟨V,l,rfl⟩ := List.mem_map.mp b
    exact InsideWarm.warmAvoid a (miss V l)
  · rw [List.length_append,List.length_map,show (warm j).length = 4 by rfl]
    omega
  intro T a
  rcases List.mem_append.mp a with h|h
  · exact ⟨(InsideWarm.warmSpec (by omega) h).1,initialArm h⟩
  obtain ⟨V,m,rfl⟩ := List.mem_map.mp h
  have sz := (low V m).1
  have l : 2 ≤ V.n := by omega
  have r : 2 ≤ (chain 1).n := by simp
  exact ⟨wideBig hn l r (miss V m) (smallNo (by rw [chainSize]; omega)),
    markedWide _ l r,by rw [OneSpare.twoSize]; omega,_,rfl⟩

/-- Separation for any mixed target. A variable target may exclude
both grafts. A packet target instead excludes every warm arm. -/
theorem WarmRow.exclude (h : WarmRow n x) (hn : 5 ≤ n)
    (t : Big (n+1) T) (v : Big (n+1) V) (s : ¬ E (spike n) V) (m : ¬ E (m0 n) V)
    (g : ¬ E (m1 n) V ∨ ∀ W, WarmArm n W → ¬ E W T) :
    ¬ Match x (row (n+1) T V) := by
  intro e
  rcases h with rfl|rfl|⟨W,rfl,w⟩
  · exact (PairStart.compare (by omega) t v e).elim (fun u => m u.2) (fun u => s u.1)
  · exact (PairStart.compare (by omega) t v e).elim (fun u => m u.2) (fun u => m u.1)
  rcases PairStart.compare (by omega) t v e with u|u
  · exact s (ProfileTrees.law.trans w.1 u.2)
  exact g.elim (fun z => z u.1) (fun z => z W w u.2)

theorem WarmArm.dive (h : WarmArm n W) (e : E W (up T)) : E W T := by
  obtain ⟨_,_,f,rfl⟩ := h
  exact SecondLift.branchDive (by omega) e

theorem WarmArm.notPack (h : WarmArm n W) (hn : 5 ≤ n)
    (t : ¬ E (spike n) T) (v : ¬ E (spike n) V) :
    ¬ E W (MixPair.pack (spike n) T V) := by
  obtain ⟨m,l,f,rfl⟩ := h
  intro e
  obtain ⟨i,a⟩ := Inside.down (by omega : 3 < n+2) e
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact noSmall (by rw [(markerSizes n).1]; omega : (spike n).n < (node f).n) a
  · exact t (ProfileTrees.law.trans m a)
  exact v (ProfileTrees.law.trans m a)

/-- The first two rows fit at excess three and four. -/
private def opening (n : Nat) :=
  [row (n+1) (spike n) (m0 n),row (n+1) (m0 n) (m0 n)]

private theorem openingPlay (hn : 5 ≤ n) : Play (3*(n+4)+3) (opening n) := by
  obtain ⟨_,a,_⟩ := markers hn
  obtain ⟨sb,s0,_⟩ := markerSizes n
  have m := (exclusions hn).1
  unfold opening
  refine ⟨?_,?_,?_,by simp,trivial⟩
  · rw [row,cost3,bSize,sb,s0]; omega
  · intro x h e
    obtain rfl := List.mem_singleton.mp h
    exact (PairStart.compare (by omega) a a e).elim (fun u => m u.1) (fun u => m u.1)
  rw [row,cost3,bSize,s0]; omega

private theorem openingAvoid (hn : 5 ≤ n) (h : x ∈ opening n) (v : Big (n+1) V) :
    ¬ Match x (row (n+1) (m1 n) V) := by
  have b := (markers hn).2.2
  obtain ⟨_,sb,ab⟩ := exclusions hn
  simp only [opening,List.mem_cons,List.not_mem_nil,or_false] at h
  intro e
  rcases h with rfl|rfl
  · exact (PairStart.compare (by omega) b v e).elim (fun u => sb u.1) (fun u => ab u.2)
  exact (PairStart.compare (by omega) b v e).elim (fun u => ab u.1) (fun u => ab u.2)

private theorem appendWarm (hn : 5 ≤ n) {us : List (Tree 1)}
    (p : TreeLegal (n+6) us) (ok : ∀ W ∈ us, Big (n+1) W) :
    Play (3*(n+4)+3) (opening n ++ us.map (row (n+1) (m1 n))) := by
  have tail := InsideWarm.fixedPlay p
  rw [show (InsideWarm.firstRows n).length = 3 by rfl] at tail
  apply DecimalExchange.join (openingPlay hn)
  · rw [show (opening n).length = 2 by rfl]
    exact tail
  intro x h y q
  obtain ⟨V,l,rfl⟩ := List.mem_map.mp q
  exact openingAvoid hn h (ok V l)

theorem warmLong (hn : 5 ≤ n) :
    ∃ ws, Play (3*(n+4)+3) ws ∧ 2^(1000*Trio.initial) ≤ ws.length ∧
      ∀ x ∈ ws, Rest n x ∧ WarmRow n x := by
  obtain ⟨us,p,len,m⟩ := warmVariables hn
  obtain ⟨s,a,b⟩ := markers hn
  obtain ⟨sa,sb,_⟩ := exclusions hn
  refine ⟨opening n ++ us.map (row (n+1) (m1 n)),?_,?_,?_⟩
  · exact appendWarm hn p (fun W a => (m W a).1)
  · apply le_trans len
    rw [List.length_append,List.length_map]
    exact Nat.le_add_left _ _
  intro x h
  rcases List.mem_append.mp h with h|h
  · simp only [opening,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨(Inside.rest hn _ _ s a).mpr (.inr sa),.inl rfl⟩
    exact ⟨(Inside.rest hn _ _ a a).mpr (.inl sa),.inr (.inl rfl)⟩
  obtain ⟨W,u,rfl⟩ := List.mem_map.mp h
  exact ⟨(Inside.rest hn _ _ b (m W u).1).mpr (.inl sb),.inr (.inr ⟨W,rfl,(m W u).2⟩)⟩

theorem warmSupply (eq : n+1 = leaves-1) :
    ∃ ws, Play (3*(n+4)+3) ws ∧ 3*(n+4)^2 < ws.length ∧
      ∀ x ∈ ws, Rest n x ∧ WarmRow n x := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  obtain ⟨ws,p,l,h⟩ := warmLong hn
  have a : n+4 = 2^48 := by unfold leaves at eq; omega
  have b : 2^98 ≤ 2^(1000*Trio.initial) :=
    Nat.pow_le_pow_right (by decide) (by decide : 98 ≤ 1000*Trio.initial)
  exact ⟨ws,p,lt_of_lt_of_le (by rw [a]; decide : 3*(n+4)^2 < 2^98) (b.trans l),h⟩

#print axioms strictPayload
#print axioms warmVariables
#print axioms WarmRow.exclude
#print axioms WarmArm.dive
#print axioms WarmArm.notPack
#print axioms warmLong
#print axioms warmSupply
end TreeThree.AfterSpike
end
