import TreeThree.SelfPaidDouble

/-! Replay the two exact common games from the ten-turn formula.
The remaining first-coordinate leaf pays for eleven missing turns
and, optionally, a much longer suffix. These pairs are expressions
in the upper-bound grammar only. -/
namespace TreeThree.SelfPaid
open TreeResearch GlobalExchange Upper ExtraCap UpperShift
open NativeBranches (real Enters)
open FundingShapes (Bi leaf B C)
open EJ (Has into hasRoot)
open Small (E)
open UpperGhost (P Y order orderP RepOK)
open T5Wide (Open)
open FriedmanOrderBridge (TREE)

variable {a : Code} (p : Pool a 4) {t s n m : Nat} {x y : Raw}
  {X V : Bi} {T S : Small.Bi} {us vs : List Two}

noncomputable def first := peak input Open
noncomputable def second := peak (input + first + 7) Open

theorem size : TREE 3 = width + doubles + first + second + 11 := by
  have eq := TenOpening.forest order
  change TREE 3 = SharedFinish.run (SharedFinish.run input + 7) - 1 at eq
  rw [←SharedFinish.openRun large] at eq
  change TREE 3 = SharedFinish.run (input + first + 7) - 1 at eq
  rw [←SharedFinish.openRun (by have := large; omega)] at eq
  change TREE 3 = input + first + 7 + second - 1 at eq
  unfold input at eq
  omega

theorem oneFlag (h : m ≤ peak s Open) (fit : s+n+1 ≤ t) :
    ∃ us, Play p t us ∧ us.length = m ∧ ∀ u ∈ us, u.1 = flag n := by
  obtain ⟨xs,leg,all,len⟩ := exactPeak h
  obtain ⟨us,play,sz,each⟩ := fixed p leg all fit
  exact ⟨us,play,sz.trans len,each⟩

theorem apart (h : ∀ u ∈ us, u.1 = flag n)
    (k : ∀ v ∈ vs, v.1 = flag m) (lt : m < n) :
    ∀ u ∈ us, ∀ v ∈ vs, ¬ rel u v := by
  intro u a v b e
  have sub := e.1
  rw [h _ a,k _ b] at sub
  exact Nat.not_le_of_gt lt (height leafValid sub)

theorem finish (room : t = 7 + (UpperShift.count + width + doubles))
    (fit : s + 1 ≤ t + first + second) (ok : n+11 ≤ peak s Open) :
    ∃ us, Play p t us ∧ us.length = first + second + (n+11) ∧ ∀ u ∈ us, Flag u := by
  have lo := UpperShift.large
  obtain ⟨xs,hx,lx,fx⟩ := oneFlag p (s:=input) (m:=first) (n:=2) (t:=t)
    le_rfl (by unfold input; omega)
  obtain ⟨ys,hy,ly,fy⟩ := oneFlag p (s:=input+first+7) (m:=second) (n:=1) (t:=t+xs.length)
    le_rfl (by unfold input; omega)
  have both := join p hx hy (apart fx fy (by decide))
  obtain ⟨zs,hz,lz,fz⟩ := oneFlag p (n:=0) (t:=t+(xs++ys).length) ok
    (by rw [List.length_append]; omega)
  have combined := join p both hz (by
    intro u m
    rcases List.mem_append.mp m with k|k
    · exact apart fx fz (by decide) u k
    exact apart fy fz (by decide) u k)
  refine ⟨_,combined,by rw [List.length_append,List.length_append,lx,ly,lz],?_⟩
  intro u m
  rcases List.mem_append.mp m with k|k
  · rcases List.mem_append.mp k with j|j
    · exact ⟨2,by decide,fx _ j⟩
    exact ⟨1,by decide,fy _ j⟩
  exact ⟨0,by decide,fz _ k⟩

theorem replay (fit : s + 5 ≤ TREE 3 + UpperShift.count) (ok : n+11 ≤ peak s Open) :
    Paid a (p.tag 3) (UpperShift.count + TREE 3 + n) := by
  obtain ⟨us,leg,len,sep⟩ := front p
  obtain ⟨vs,play,sz,all⟩ := finish p (t:=7+us.length) (by omega)
    (by have := size; omega) ok
  have joined := join p leg play (fun u m v k => sep u m v (all v k))
  refine ⟨_,joined.1,joined.2,?_⟩
  rw [List.length_append,len,sz,size]
  omega

theorem paidMore (h : n+11 ≤ peak (TREE 3) Open) :
    Paid a (p.tag 3) (UpperShift.count + TREE 3 + n) :=
  replay p (by have := UpperShift.large; omega) h

theorem paid : Paid a (p.tag 3) (UpperShift.count + TREE 3) := by
  have big : 8 ≤ TREE 3 := by have := size; omega
  apply paidMore p (n:=0)
  rw [OpenFormula.split big]
  have le := SafeBound.large.trans ((enough _).trans (funded big))
  omega

#print axioms size
#print axioms replay
#print axioms paidMore
#print axioms paid
end TreeThree.SelfPaid
