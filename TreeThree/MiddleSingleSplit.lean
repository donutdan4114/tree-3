import TreeThree.MiddleSingleReplay
import TreeThree.TrioCutOpt

/-! A late unaffordable large pair gives a descending reserve of large
pairs, then a buffer of pairs on the line, then a replay of the suffix. -/
noncomputable section
namespace TreeThree.MiddleSingle
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (up upIn upSize)
open StarWarm (B J noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open MarkedCut (mid)
open MiddleCut (Pairs bTop)
open TrioNext (Opt Live)
open ArmReplay (stem stemSize stemIn)
open MixPair (pack packSize)

variable {k s r t i n : Nat} {C D T V W T' V' : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}

theorem affordable (hk : 6 ≤ k) (big : 5*(k+3)+5 ≤ s)
    (prior : ∀ x ∈ pre, Tall k x) (opt : Opt s (Live (Pairs k) pre) (y::xs))
    (miss : ¬ Tall k y) (live : Live (Pairs k) pre z) (tallz : Tall k z) :
    cost z ≤ s := by
  by_contra! more
  obtain ⟨D,g,d⟩ := Single.view ⟨(opt.2.1 y (.head _)).1,miss⟩
  have size := (TrioNext.mono g.2).trans opt.1.1
  obtain ⟨ws,init,len,stay⟩ := reserve hk (by omega : 3*(k+3)+2 ≤ s) ⟨live.1,tallz⟩ more
  have fit : cost (line k D)+(2*(k+3)+3)+1 ≤ s+ws.length := by omega
  obtain ⟨us,beg,n,facts⟩ := filler k D fit
  have paid : 2*s+2 ≤ s+ws.length+us.length+(k+3) := by omega
  obtain ⟨ys,play,l,ok⟩ := replay hk d size opt.1.2.2
    (fun x m => (opt.2.1 x (.tail _ m)).1)
    (fun x m e => opt.1.2.1 x m (TrioNext.law.trans g.1 e)) paid
  have tail : Play (s+ws.length) (us++ys) :=
    DecimalExchange.join beg play (fun u m v a => (ok v a).2 u (facts u m).1)
  have later : ∀ v ∈ us++ys, Single k v := List.forall_mem_append.mpr
    ⟨fun u m => Fill.single hk d (facts u m).1,fun v a => (ok v a).1⟩
  have joined := DecimalExchange.join init tail
    (fun u m v a e => (later v a).2 ((stay u m).1.2.map e))
  have front : ∀ u ∈ ws, Live (Pairs k) pre u := by
    intro u m
    obtain ⟨h,q⟩ := stay u m
    exact ⟨h.1,fun x l e => live.2 x l (TrioNext.law.trans e q)⟩
  have rest : ∀ v ∈ us++ys, Live (Pairs k) pre v :=
    fun v a => ⟨(later v a).1,fun x m e => (later v a).2 ((prior x m).map e)⟩
  have cap := opt.2.2 _ joined (List.forall_mem_append.mpr ⟨front,rest⟩)
  simp only [List.length_append,List.length_cons] at cap
  omega

theorem split (hk : 6 ≤ k) (big : 5*(k+3)+5 ≤ s) (opt : Opt s (Pairs k) xs) :
    ∃ pre tail, xs = pre++tail ∧ Opt s (Large k) pre ∧
      Opt (s+pre.length) (Single k) tail := by
  apply TrioCutOpt.cut (H:=Tall k) (fun a b => a.map b) (expand hk) opt
  rintro pre y rest rfl prior miss z m a
  have sub := TrioNext.Opt.suffix (pre:=pre) (tail:=y::rest) opt
  exact affordable hk (by omega) prior sub miss (sub.2.1 _ (.tail _ m)) a


#print axioms affordable
#print axioms split
end TreeThree.MiddleSingle
end
