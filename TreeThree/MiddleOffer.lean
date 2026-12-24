import TreeThree.MiddlePay

/-! At the first fixed upper arm all surviving strictly larger
upper arms can already be played with their two middle arms. -/
noncomputable section
namespace TreeThree.MiddleCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush bushSize up upIn upSize)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (Product top mid Later)
variable {k s r : Nat} {C D W T V : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}
open ArmReplay (stem stemSize stemIn)
open MiddlePacket (R Rsize Rmid stemMid)

theorem separate (a : Strict k x) (b : Pairs k y) : ¬ Match x y :=
  fun e => b.2 (a.2.map e)

theorem delayed (eq : k = leaves-1) (opt : Opt (Trio.initial+2) (Product k) (pre++y::xs))
    (literalY : Pairs k y) : 2*Trio.initial ≤ Trio.initial+2+pre.length := by
  have hk : 6 ≤ k := by subst k; decide
  by_contra! small
  let s := Trio.initial+2+pre.length
  have s0 : 1 ≤ s := by unfold s; omega
  obtain ⟨C,D,g,c,d,_⟩ := literalY.orient
  have play : Play s (y::xs) := opt.suffix.1
  have size := (TrioNext.mono g.2).trans play.1
  obtain ⟨ws,a,l,h⟩ := warm eq
  obtain ⟨paid,beats⟩ := early (by decide : 1 ≤ Trio.initial) l small.le
  obtain ⟨ys,b,n,out⟩ := replay hk c d size play.2.2
    (fun p m => (opt.suffix.2.1 p (.tail _ m)).1)
    (fun p m e => play.2.1 p m (TrioNext.law.trans g.1 e))
    (r:=Trio.initial+2+ws.length) (le_trans (fee eq s0) (by unfold s; omega))
  have run := DecimalExchange.join a b (fun u m v j => separate (h u m) (out v j).1)
  have cap := opt.2.2 _ run (List.forall_mem_append.mpr
    ⟨fun p m => (h p m).1,fun p m => (out p m).1.1⟩)
  rw [List.length_append,n,List.length_append,List.length_cons] at cap
  have := Nat.le_mul_of_pos_left xs.length (by omega : 0 < k+1)
  omega

theorem afford (eq : k = leaves-1) (large : 2*Trio.initial ≤ s)
    (hi : ∀ u ∈ pre, Raised k u) (opt : Opt s (Live (Product k) pre) (y::xs))
    (miss : ¬ Raised k y) (live : Live (Product k) pre z) (raisedZ : Raised k z) :
    cost z ≤ s := by
  by_contra! more
  have hk : 6 ≤ k := by subst k; decide
  have big : 3*k+10 ≤ s := by
    have : 3*k+10 ≤ 2*Trio.initial := by subst k; decide
    omega
  obtain ⟨C,D,g,c,d,le⟩ := Pairs.orient ⟨(opt.2.1 y (.head _)).1,miss⟩
  have size := (TrioNext.mono g.2).trans opt.1.1
  obtain ⟨ws,a,l,h⟩ := reserve hk big ⟨live.1,raisedZ⟩ more
  obtain ⟨us,b,n,out⟩ := payRows eq large l size le c
  obtain ⟨ys,run,m,info⟩ := replay hk c d size opt.1.2.2
    (fun p j => (opt.2.1 p (.tail _ j)).1)
    (fun p j e => opt.1.2.1 p j (TrioNext.law.trans g.1 e))
    (r:=s+ws.length+us.length) (le_trans (fee eq (by omega : 1 ≤ s)) (by omega))
  have tail := DecimalExchange.join b run (by
    intro u j v i e
    obtain ⟨P,Q,rfl,f,h,p,q⟩ := (out u j).2
    exact (info v i).2 P Q f h p q e)
  have later : ∀ p ∈ us++ys, Pairs k p := List.forall_mem_append.mpr
    ⟨fun p m => (out p m).1,fun p m => (info p m).1⟩
  have play := DecimalExchange.join a tail (fun u j v i => separate (h u j).1 (later v i))
  have cap := opt.2.2 _ play (List.forall_mem_append.mpr
    ⟨fun p j => ⟨(h p j).1.1,fun w i e => live.2 w i (TrioNext.law.trans e (h p j).2)⟩,
     fun p j => ⟨(later p j).1,fun w i e => (later p j).2 ((hi w i).map e)⟩⟩)
  rw [List.length_append,List.length_append,m,List.length_cons] at cap
  have := Nat.le_mul_of_pos_left xs.length (by omega : 0 < k+1)
  omega

#print axioms separate
#print axioms delayed
#print axioms afford
end TreeThree.MiddleCut
end
