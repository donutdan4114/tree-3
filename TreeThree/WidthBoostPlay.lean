import TreeThree.WidthBoostFrames
import TreeThree.WidthBoostBridge

/-! Spend the previous lower bound, including its one-colour endgame,
entirely inside the marked game. After two preparatory moves, use four
side arms, three, two twice, and one. The two blocks of width two are
separated by the minimum size of either side arm. -/
namespace TreeThree.WidthBoost
open TreeResearch GlobalExchange
open NativeBranches FundingShapes
open EJ (Has)
open T5 (frame arms)
open T5Wide (Open)
open Shift (Payload)
open Band (Play)
open GoucherRuns (weak)
open NineQuad (front frontValid frontMark edges edgesClear)
open MarkerGrowth (iterate)
open PureFinal (width allowance rounds count lower)
open PureBudget (run)
open SafeBound (base)
open HyperBound (cost)
open DGoal (Safe)

variable {p Y : Small.Bi} {w U V : Bi} {t n m : Nat}

private theorem initial (s : Payload w) : Spine.Run 10 (front (unary B w)) := by
  refine ⟨?_,?_,?_,by simp,trivial⟩
  · dsimp only
    rw [T5.frameSize s.size]; decide
  · intro U m e
    obtain rfl := List.mem_singleton.mp m
    have : 5 ≤ 4 := (MixedOrder.frameMatch s.size (EightGreen.noTag edgesClear) e).le
    contradiction
  dsimp only
  rw [T5.frameSize s.size]; decide

private theorem separate (s : Payload w) (h : U ∈ front (unary B w))
    (v : Shape p Y w (leaf C) 3 id V) : ¬ Enters U V := by
  obtain ⟨_,⟨ys,no,eq⟩,X,rfl⟩ := v
  intro e
  rcases List.mem_cons.mp h with rfl|m
  · rw [eq] at e
    have : 5 ≤ 4 := (MixedOrder.frameMatch s.size no e).le
    contradiction
  obtain rfl := List.mem_singleton.mp m
  have clear : ∀ i, ¬ Enters (unary B w) (arms X (Greens.gs 3) i) := by
    intro i k
    have sub : Enters (frame (unary B w) (arms X (Greens.gs 3)))
        (frame (unary B w) ys) := eq ▸ EChain.self _
    obtain ⟨g,_,hit⟩ := MixedOrder.frameMatch s.size no sub
    exact no (g i) (EJ.into k (hit i))
  obtain ⟨f,inj,sub⟩ := MixedOrder.frameMatch s.size clear e
  have forced (i : Fin 4) (d : edges i = unary C (leaf C)) : f i = 0 := by
    have cmp := sub i
    rw [d] at cmp
    cases h : f i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [h] at cmp
      exact absurd (EChain.mono cmp) (by decide : ¬ 2 ≤ 1)
  exact absurd (inj ((forced 0 rfl).trans (forced 1 rfl).symm)) (by decide)

theorem nine : 9 ≤ weak 3 := by
  obtain ⟨xs,ok,_,len⟩ := Layers.blocks 0 (Layers.top 4+1) 4
  have cap := (peakSpec 4 (fun _ : TreeResearch.Tree 1 => True)).2 _ ok (fun _ _ => trivial)
  rw [List.length_map] at cap
  have low := MarkerGrowth.closePow (t:=4) (by decide)
  rw [Cascade.close] at low
  change 9 ≤ peak 4 (fun _ : TreeResearch.Tree 1 => True)
  omega

theorem wideFour (r : Shift.Order p Y w) :
    Play (Wide p Y w 4) 10 (2+weak 3) := by
  have pre : Play (fun T => T ∈ front (unary B w)) 10 2 :=
    ⟨_,initial r.payload,Nat.le_refl _,fun _ h => h⟩
  have four : Play (Shape p Y w (leaf C) 3 id) (10+2) (weak 3) :=
    greenPlay r (x:=3) (Nat.le_refl _) (by decide)
  have high : Play (Wide p Y w 4) 10 (2+weak 3) := by
    refine Guard.joinPlay pre four ?_ ?_ (separate r.payload)
    · intro U h
      refine ⟨tagGood (frontValid r h) (frontMark h),?_⟩
      rcases List.mem_cons.mp h with rfl|m
      · exact ⟨5,by decide,Greens.gs 5,EightGreen.noTag (fun _ => Eight.green),rfl⟩
      obtain rfl := List.mem_singleton.mp m
      exact ⟨4,Nat.le_refl _,edges,EightGreen.noTag edgesClear,rfl⟩
    exact fun h => ⟨h.1,4,Nat.le_refl _,h.2.1⟩
  exact high

theorem wideStart (r : Shift.Order p Y w) : Play (Wide p Y w 3) 10 (2+9+width) := by
  have high : Play (Wide p Y w 4) 10 (2+9) :=
    (wideFour r).weaken (fun h => h) (Nat.add_le_add_left nine 2)
  exact descend r.payload high
    (greenPlay r (k:=2) (x:=8) (Nat.le_refl width) (by decide))

private theorem splitTwo (s : Payload w)
    (u : Shape p Y w (unary C (leaf C)) 1 (unary C) U)
    (v : Shape p Y w (leaf C) 1 id V) : ¬ Enters U V := by
  obtain ⟨_,_,X,rfl⟩ := u
  obtain ⟨_,⟨ys,no,eq⟩,Z,rfl⟩ := v
  have clear : ∀ i, ¬ Enters (unary B w) (arms Z (Greens.gs 1) i) := by
    intro i k
    have sub : Enters (frame (unary B w) (arms Z (Greens.gs 1)))
        (frame (unary B w) ys) := eq ▸ EChain.self _
    obtain ⟨g,_,hit⟩ := MixedOrder.frameMatch s.size no sub
    exact no (g i) (EJ.into k (hit i))
  intro e
  obtain ⟨f,inj,sub⟩ := MixedOrder.frameMatch s.size clear e
  obtain ⟨j,eq⟩ := Finite.surjective_of_injective inj 1
  have hit := sub j
  rw [eq] at hit
  rcases EJPrelude.twoCases j with rfl|rfl
  · have le : (unary C X).nodes.length ≤ 1 := EChain.mono hit
    rw [T5.unarySize] at le
    have : 0 < X.nodes.length := List.length_pos_of_mem X.root
    omega
  exact absurd (EChain.mono hit) (by decide : ¬ 2 ≤ 1)

theorem twice (r : Shift.Order p Y w) {x y : Nat}
    (a : n ≤ peak x Open) (b : m ≤ peak y Open) (first : x+8 ≤ t) (next : y+6 ≤ t+n) :
    Play (fun T => Allowed p Y w T ∧ Width w 2 T) t (n+m) := by
  have h : Play (Shape p Y w (unary C (leaf C)) 1 (unary C)) t n :=
    openPlay r (a:=1) Eight.stem (by decide) (fun X => (T5.unarySize X).le)
      GreensOrder.cancelUnary ShiftGood.unitClean a
      (by change x+1+(5+1*2) ≤ t; omega)
  have g : Play (Shape p Y w (leaf C) 1 id) (t+n) m :=
    openPlay r (a:=0) Eight.green (by decide) (fun _ => Nat.le_refl _) (fun h => h)
      (fun h => h) b (by change y+0+(5+1*1) ≤ t+n; omega)
  exact Guard.joinPlay h g (fun u => ⟨u.1,u.2.1⟩) (fun u => ⟨u.1,u.2.1⟩) (splitTwo r.payload)

noncomputable def core := iterate run rounds base

theorem available : core + weak count ≤ peak (15+width+allowance) Open := by
  have play := Hyper.global SafeBound.large SafeSeed.seed (Nat.le_refl _) rounds
  have fit : 8+cost base*rounds ≤ 14+width+allowance+1 := by
    rw [PureFinal.rounds,SafeBound.held]
    have := Nat.mul_div_le (7+width+allowance) (cost base)
    omega
  have tail : core ≤ peak (14+width+allowance+1) Safe :=
    play.trans (FundingTail.peakMono _ fit)
  have h := SafeCredit.extend tail
  rw [show 14+width+allowance+1=15+width+allowance by omega,
    show core+(14+width+allowance) = count by unfold PureFinal.count core; omega] at h
  exact h

theorem wideTwo (r : Shift.Order p Y w) :
    Play (Wide p Y w 2) 10 (2+9+width+(allowance+(core+weak count))) := by
  have h := wideStart r
  have g := twice r (t:=10+(2+9+width)) PureFinal.loaded available (by omega) (by omega)
  refine Guard.joinPlay h g ?_ (fun u => ⟨u.1,2,Nat.le_refl _,u.2⟩) ?_
  · rintro U ⟨a,k,le,wid⟩
    exact ⟨a,k,by omega,wid⟩
  rintro U V ⟨_,k,le,wid⟩ b e
  have := widthOrder r.payload wid b.2 e
  omega

theorem onePlay (r : Shift.Order p Y w) {x b : Nat} (fit : x+5 ≤ b) :
    Play (Shape p Y w (leaf C) 0 id) b (peak x Open) :=
  openPlay r (a:=0) Eight.green (by decide) (fun _ => Nat.le_refl _) (fun h => h)
    (fun h => h) (x:=x) (Nat.le_refl _)
    (by change x+0+(5+0*1) ≤ b; omega)

theorem reserve (r : Shift.Order p Y w) :
    lower + peak lower Open ≤ 10 + Twin.marked p Y w 10 := by
  let n := 2+9+width+(allowance+(core+weak count))
  have budget : 10+n = lower+7 := by
    rw [equality]
    unfold n core PureFinal.count
    omega
  have endGame : Play (Shape p Y w (leaf C) 0 id) (10+n) (peak lower Open) :=
    onePlay r (by omega)
  obtain ⟨xs,ok,len,good⟩ := descend r.payload (wideTwo r) endGame
  have play : TreeLegal 10 (xs.map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) ok
  have limit : (xs.map real).length ≤ Twin.marked p Y w 10 := by
    apply (peakSpec ..).2 _ play
    intro T m
    obtain ⟨X,h,rfl⟩ := List.mem_map.mp m
    exact (good X h).1
  rw [List.length_map] at limit
  change n + peak lower Open ≤ xs.length at len
  omega

#print axioms wideStart
#print axioms twice
#print axioms available
#print axioms reserve
end TreeThree.WidthBoost
