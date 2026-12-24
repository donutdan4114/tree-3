import TreeThree.MarkedBase

/-! An unmarked move with a low arm can never make the first
transition after the three stars. The all-high fillers fit immediately. -/
noncomputable section
namespace TreeThree.MarkedCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush up upIn upSize)
open StarWarm (A B J leaves high fitsA)
open UnaryWarm (aSize bSize jSize Quiet cost3)
open GuardPair (fork left forkSize)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt)
open JointPack (Marked)
open StarSpare (High)
open MixOrder (Both)
variable {k s r : Nat} {C V L T W U : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}

open FullCode (full fullDegree)
open MixCode (Recode price choose reflect)

theorem low (eq : k = leaves-1) (large : 2*Trio.initial ≤ s)
    (prior : ∀ z ∈ pre, Marked k z)
    (opt : Opt s (TrioNext.Live (Permit k) pre) (y::xs)) : High (A k) y := by
  intro i
  by_contra no
  have hk : 6 ≤ k := by subst k; decide
  have t : Trio.initial = 3*k+8 := by subst k; decide
  have hd : 3 ≤ k := by omega
  obtain ⟨us,start,len,info⟩ := filler (k:=k) (r:=s) large (ProfileTrees.law.refl (A k))
    (ProfileTrees.law.refl (A k)) (by rw [aSize]; omega)
  have firstOk : ∀ v ∈ us, TrioNext.Live (Permit k) pre v := by
    intro v m
    obtain ⟨h,W,rfl⟩ := info v m
    have q : Quiet k (A k) :=
      ⟨Slot.gap k,StarWarm.noSmall (by rw [jSize,aSize]; omega)⟩
    exact allowed prior (above hk h q q.1)
  obtain ⟨I,J,order⟩ := MixOrder.orient y i
  have h := opt.1.1
  rw [order.price] at h
  have small : (fork I J).n ≤ s+1 := by rw [forkSize]; omega
  have fits := FullSize.fit no (show (y i).n ≤ 2*s by omega)
  obtain ⟨c,kit,ban⟩ := StarHigh.make hd (by omega : 1 ≤ 2*s) fits
  obtain ⟨pay,_⟩ := StarHigh.pay (by subst k; decide : k+1 ≤ 2^48) (by omega : k+1 ≤ s)
    (by omega : 0 < s) len
  have never : ∀ v ∈ xs, ¬ Match ![y i,I,J] v :=
    fun v m e => opt.1.2.1 v m (TrioNext.law.trans order.1 e)
  obtain ⟨ys,legal,num,seen⟩ := MixReplay.encode
    (R:=Recode (y i) (fork I J) (full k (2*(2*s))) c) opt.1.2.2 never
    (fun _ => choose) (fun _ _ => price kit small) (fun _ _ _ _ => reflect kit) pay
  have out : ∀ v ∈ ys, Three v ∧ ¬ High (A k) v := by
    intro v m
    obtain ⟨z,_,p,a,j,rfl⟩ := seen _ m
    refine ⟨ArmReplay.allow (c:=id) (x:=p) (i:=0) (price kit small a).1.1,?_⟩
    intro high
    have bad : E (A k) (p 0) := high 0
    cases a with
    | one _ miss => exact ban _ miss bad
    | two => exact fullDegree _ _ bad
  have tail : ∀ v ∈ ys, TrioNext.Live (Permit k) pre v := by
    intro v m
    obtain ⟨ok,bad⟩ := out v m
    have a : High (A k) (first k) := (DoubleStar.introRows
      (show first k ∈ FiveRows.rows k from .head _)).1
    exact allowed prior ⟨⟨ok,fun e => bad (a.map e)⟩,fun g => bad (DoubleStar.allHigh g)⟩
  have joined := DecimalExchange.join start legal
    (fun u m v n e => (out v n).2 ((info u m).1.map e))
  have cap := opt.2.2 _ joined (List.forall_mem_append.mpr ⟨firstOk,tail⟩)
  rw [List.length_append,List.length_cons,num] at cap
  have pos : 0 < StarHigh.fee k (2*s) := by have := kit.wide; omega
  have := Nat.le_mul_of_pos_left xs.length pos
  have := MarkedPay.pay large
  omega

#print axioms low
end TreeThree.MarkedCut
end
