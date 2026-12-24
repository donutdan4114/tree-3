import TreeThree.ArmReplay
import TreeThree.BinReplay
import TreeThree.BandTail
import BinaryFunding

/-! A binary triple cannot occur early in an optimum. Its three arms
fit one binary pattern, so each later triple has an arm that can be
recoded in the binary class. -/
noncomputable section
namespace TreeThree.BinaryDelay
open TreeResearch GlobalExchange
open ProfileTrees (E)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three triple)
open TrioNext (Opt)
open GuardPair (fork)
open BinaryFunding (q binary)
open BinaryNative (star)
variable {A B P : Tree 1} {x y : Trio} {t H s : Nat} {xs pre tail : List Trio}

def All (x : Trio) := ∀ i, binary (x i)

theorem closed (e : Match x y) (b : All y) : All x := by
  obtain ⟨f,_,h⟩ := e
  exact fun i => BinaryFunding.closed (h i) (b _)

theorem forkBinary (a : binary A) (b : binary B) : binary (fork A B) := by
  apply BinReplay.nativeBinary
  apply BinaryBudget.binaryGraft (by decide : 2 ≤ 2)
  intro i
  rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
  · exact BinReplay.codeBinary a
  exact BinReplay.codeBinary b

def pattern (x : Trio) := fork (x 0) (fork (x 1) (x 2))

theorem patternSize (x : Trio) : (pattern x).n = cost x+2 := by
  rw [pattern,GuardPair.forkSize,GuardPair.forkSize,cost]
  omega

theorem sub (x : Trio) (i) : E (x i) (pattern x) := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact GuardPair.left _ _
  · exact ProfileTrees.law.trans (GuardPair.left _ _) (GuardPair.right _ _)
  exact ProfileTrees.law.trans (GuardPair.right _ _) (GuardPair.right _ _)

theorem missing (h : ¬ Match x y) : ∃ i, ¬ E (pattern x) (y i) := by
  by_contra! all
  exact h ⟨id,Function.injective_id,fun i => ProfileTrees.law.trans (sub x i) (all i)⟩

theorem code (large : 64 ≤ H) (bin : binary P) (small : P.n ≤ H) :
    ∃ c : Tree 1 → Tree 1,
      (∀ T, ¬ E P T → 3 ≤ (c T).n ∧ (c T).n ≤ q H*T.n ∧ ¬ E star (c T)) ∧
      ∀ U V, ¬ E P U → ¬ E P V → E (c U) (c V) → E U V := by
  obtain ⟨c,branch,good,back⟩ := BinaryNative.lemma4 H large P bin small
  refine ⟨c,?_,back⟩
  intro T avoid
  obtain ⟨b,size⟩ := good _ avoid
  refine ⟨?_,size,fun e => (BinaryNative.binaryIff _).mp b (BinaryNative.whole.mpr e)⟩
  obtain ⟨u,v,h⟩ := branch T
  rw [h]
  change 3 ≤ (CompilerMarkers.pair u v).nodes.length
  have a : 0 < u.nodes.length := (NativeBranches.real u).nonempty
  have l : 0 < v.nodes.length := (NativeBranches.real v).nonempty
  rw [CompilerMarkers.sizePair]
  omega

theorem positive (H : Nat) : 0 < q H := Nat.pow_pos (by omega : 0 < H+2)

/-- Add the same three-leaf star inside a fork on every arm of
an unrestricted triple game. This costs exactly fifteen vertices. -/
def supply (t : Nat) := QuadPhase.triples (t-15)

theorem warm (ht : 15 ≤ t) :
    ∃ ws, Play t ws ∧ (∀ z ∈ ws, Three z) ∧ ws.length = supply t ∧
      ∀ z ∈ ws, ∀ i, E star (z i) := by
  obtain ⟨us,ok,len⟩ := (QuadPhase.spec (t-15)).1
  refine ⟨us.map (GuardPrefix.wrap star),GuardPrefix.pack ok (by
    rw [OuterReserveObstruction.starSize]; omega),?_,by rw [List.length_map,len]; rfl,?_⟩
  · intro z m i
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact GuardPair.forkBig _ _
  intro z m i
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
  exact GuardPair.left _ _

open TrioMore (threeBands twoBands)
open GoucherRuns (weak)

def credit (t : Nat) := threeBands (t-15) + twoBands (t-15+threeBands (t-15))
def horizon (t : Nat) := Spine.twos (t + credit t - 30)

theorem exactSupply (ht : 42 ≤ t) :
    supply t = credit t + weak (t+credit t-18) := by
  rw [supply,TrioMore.length (by omega),credit]
  congr 2
  omega

theorem raiseTower (k n : Nat) : SortedSupply.E k (Spine.twos n) = Spine.twos (n+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [SortedSupply.expStep,ih,← Nat.add_assoc,Spine.twos]

theorem reach (ht : 42 ≤ t) : t+credit t+3 ≤ horizon t := by
  have step (x : Nat) (big : 11 ≤ x) : x+34 ≤ 2^x := by
    induction x,big using Nat.le_induction with
    | base => decide
    | succ x _ ih => rw [Nat.pow_succ]; omega
  have n := step (t+credit t-31) (by omega)
  have l := Nat.pow_le_pow_right (by decide : 0 < 2) (Spine.taller (t+credit t-31)).le
  rw [horizon,show t+credit t-30=t+credit t-31+1 by omega,Spine.twos]
  omega

theorem large (ht : 42 ≤ t) : 64 ≤ horizon t := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 6 ≤ Spine.twos (t+credit t-31) by have := Spine.taller (t+credit t-31); omega)
  rw [horizon,show t+credit t-30=t+credit t-31+1 by omega,Spine.twos]
  exact a

theorem pays (ht : 42 ≤ t) :
    q (horizon t)*(horizon t+2) ≤ supply t := by
  apply (BinaryFunding.supplyPays (large ht)).trans
  rw [horizon,raiseTower,show t+credit t-30+12=t+credit t-18 by omega,exactSupply ht]
  exact (BandTail.weakTower _ (by omega)).trans (Nat.le_add_left _ _)


theorem space (ht : 42 ≤ t) : horizon t + 2 ≤ supply t := by
  apply le_trans _ (pays ht)
  exact Nat.le_mul_of_pos_left _ (positive _)

/-- Every entirely binary move must wait. No assumption is made
about any of the other moves before the cut. -/
theorem delay (ht : 42 ≤ t) (opt : Opt t Three (pre++x::tail)) (bin : All x) :
    horizon t < t+pre.length+2 := by
  by_contra! early
  have suf := opt.suffix.1
  have small : (pattern x).n ≤ horizon t := by
    rw [patternSize]
    have := suf.1
    omega
  have b : binary (pattern x) := forkBinary (bin 0) (forkBinary (bin 1) (bin 2))
  obtain ⟨c,spec,back⟩ := code (large ht) b small
  obtain ⟨ws,ok,permit,len,seen⟩ := warm (t:=t) (by omega)
  have fit : q (horizon t)*(t+pre.length+1)+2*q (horizon t)+2*star.n+2 ≤ t+ws.length := by
    have n := Nat.mul_le_mul_left (q (horizon t))
      (by omega : t+pre.length+1+2 ≤ horizon t+2)
    rw [Nat.mul_add, Nat.mul_comm _ 2] at n
    rw [len,OuterReserveObstruction.starSize]
    have := pays ht
    omega
  obtain ⟨ys,legal,all,num,safe⟩ := ArmReplay.replay (P:=fun T => ¬ E (pattern x) T)
    (positive _) suf.2.2 (fun y m => missing (suf.2.1 y m)) spec back fit
  have join : Play t (ws++ys) := by
    apply DecimalExchange.join ok legal
    intro u l v r e
    obtain ⟨i,h⟩ := safe _ r
    obtain ⟨f,inj,m⟩ := e
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
    exact h (ProfileTrees.law.trans (seen u l j) (m j))
  have cap := opt.2.2 _ join (List.forall_mem_append.mpr ⟨permit,all⟩)
  rw [List.length_append,List.length_append,List.length_cons,len,num] at cap
  have le := Nat.le_mul_of_pos_left tail.length (positive (horizon t))
  have := space ht
  omega

theorem length (ht : 42 ≤ t) (opt : Opt t Three xs) : horizon t+2 ≤ xs.length := by
  obtain ⟨ws,ok,permit,len,_⟩ := warm (t:=t) (by omega)
  exact (space ht).trans (len ▸ opt.2.2 _ ok permit : supply t ≤ xs.length)

/-- A whole initial segment avoids binary triples. -/
theorem before {k : Nat} (ht : 42 ≤ t) (opt : Opt t Three xs) (cut : t+k < horizon t)
    (m : x ∈ xs.take k) : ¬ All x := by
  obtain ⟨ls,rs,h⟩ := List.append_of_mem m
  have e : xs = ls ++ x::(rs ++ xs.drop k) := by
    conv => lhs; rw [←List.take_append_drop k xs,h,List.append_assoc]
    rfl
  have le : ls.length+1 ≤ k := by
    have a := congrArg List.length h
    rw [List.length_take,List.length_append,List.length_cons] at a
    omega
  intro b
  have d := delay ht (pre:=ls) (tail:=rs ++ xs.drop k) (e ▸ opt) b
  omega

/-- Every eligible all-binary shape below the horizon occurs, up to
mutual embedding. The play and its opening need not be known. -/
theorem forced (ht : 42 ≤ t) (opt : Opt t Three xs) (p : Three x)
    (bin : All x) (lo : cost x < horizon t) : Profile.Present Match xs x := by
  let k := horizon t-1-t
  have cap := reach ht
  have cut : t+k < horizon t := by unfold k; omega
  have e : Opt t Three (xs.take k ++ xs.drop k) := by rw [List.take_append_drop]; exact opt
  have live : TrioNext.Live Three (xs.take k) x :=
    ⟨p,fun _ m h => before ht opt cut m (closed h bin)⟩
  have fit : cost x ≤ t+(xs.take k).length := by
    have huge := length ht opt
    rw [List.length_take]
    unfold k
    omega
  obtain ⟨y,m,u,v⟩ := e.suffix.maxed.initial TrioNext.law live fit
  exact ⟨y,List.mem_of_mem_drop m,u,v⟩

theorem first (ht : 42 ≤ t) (opt : Opt t Three (x::xs)) : ¬ All x := by
  intro b
  have d := delay ht (pre:=[]) opt b
  have := reach ht
  rw [List.length_nil] at d
  omega

theorem actual (play : Play Trio.initial xs) (ok : ∀ z ∈ xs, Three z)
    (len : xs.length = triple Trio.initial) :
    (∀ pre x tail, xs = pre++x::tail → Trio.initial+pre.length+2 ≤ horizon Trio.initial →
      ¬ All x) ∧
    (∀ x, Three x → All x → cost x < horizon Trio.initial → Profile.Present Match xs x) := by
  have opt := TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len
  have ht : 42 ≤ Trio.initial := by decide
  refine ⟨?_,fun _ p b s => forced ht opt p b s⟩
  rintro pre x tail rfl bound b
  exact (not_lt_of_ge bound) (delay ht opt b)

theorem nextThree (ht : 42 ≤ t) (opt : Opt t Three xs)
    (p : Three x) (bin : All x) (costBound : cost x ≤ t+3) :
    Profile.Present Match xs x := by
  apply forced ht opt p bin
  have h := reach ht
  have pos : 0 < credit t := by
    have : 0 < triple (t-15) := by
      have a := (TrioMore.tripleSpec (t-15)).2
      let z : Trio := fun _ => RayShape.bush 2
      have q : Play (t-15) [z] := by
        refine ⟨?_,by simp,trivial⟩
        simp [cost,z]
        omega
      exact a [z] q (by simp [Three,z])
    unfold credit threeBands
    omega
  omega

/-- A completely explicit subrange, independent of the auxiliary
maxima in the stronger horizon. -/
theorem explicit (ht : 42 ≤ t) (opt : Opt t Three xs) (p : Three x)
    (bin : All x) (low : cost x < Spine.twos (t-30)) : Profile.Present Match xs x := by
  have mono {a b : Nat} (e : a ≤ b) : Spine.twos a ≤ Spine.twos b := by
    induction b,e using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih =>
      rw [Spine.twos]
      exact ih.trans (Nat.lt_two_pow_self.le)
  exact forced ht opt p bin (low.trans_le (mono (by omega : t-30 ≤ t+credit t-30)))

theorem atStart (play : Play Trio.initial xs) (ok : ∀ z ∈ xs, Three z)
    (len : xs.length = triple Trio.initial) (p : Three x) (bin : All x)
    (low : cost x < Spine.twos 844424930131937) : Profile.Present Match xs x :=
  explicit (by decide : 42 ≤ Trio.initial)
    (TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len) p bin low

#print axioms delay
#print axioms forced
#print axioms actual
#print axioms nextThree
end TreeThree.BinaryDelay
end
