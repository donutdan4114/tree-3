import TreeThree.MarkedQuiet
import TreeThree.MarkedTrim

/-! Spending a later marked move on decreasing prunings makes
a whole one-colour game affordable. It pays for the exchange. -/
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

open JointQuiet (Params Image)

theorem orient (hk : 6 ≤ k) (a : Permit k y) (h : High (A k) y) (m : ¬ Marked k y) :
    ∃ C V L, Params k C V ∧ Both y ![C,V,L] := by
  unfold Marked at m
  push_neg at m
  obtain ⟨i,b,j⟩ := m
  obtain ⟨V,L,g⟩ := MixOrder.orient y i
  by_cases v : E (B k) V
  · have l : ¬ E (B k) L := by
      intro e
      apply a.2
      apply TrioNext.law.trans _ g.2
      refine ⟨![1,2,0],by decide,?_⟩
      intro r
      rcases (by decide : ∀ r : Fin 3, r=0 ∨ r=1 ∨ r=2) r with rfl|rfl|rfl
      · exact v
      · exact e
      exact h i
    refine ⟨y i,L,V,⟨hk,h i,⟨b,j⟩,l⟩,?_,?_⟩
    · exact TrioNext.law.trans g.1 (MixOrder.either (ProfileTrees.law.refl _)
        (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩))
    exact TrioNext.law.trans (MixOrder.either (ProfileTrees.law.refl _)
      (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩)) g.2
  exact ⟨_,_,_,⟨hk,h i,⟨b,j⟩,v⟩,g⟩

theorem replay (large : 2*(3*k+8) ≤ s) (a : Params k C V)
    (g : Both y ![C,V,L]) (opt : Opt s (TrioNext.Live (Permit k) pre) (y::xs))
    (ex : ∀ p ∈ xs, ¬ Match ![J k,J k,J k] p) (paid : s+1+3*s ≤ r) :
    ∃ ys, Play r ys ∧ ys.length = xs.length ∧ ∀ p ∈ ys,
      Later k p ∧ ∀ W, ¬ Match (fill (up C) (J k) W) p := by
  have size : cost ![C,V,L] ≤ s := (TrioNext.mono g.2).trans opt.1.1
  have has (x) (m : x ∈ xs) : ∃ p, Image k C V L x p :=
    JointQuiet.choose (.inr (ProfileTrees.law.refl _)) (opt.2.1 x (.tail _ m)).1.2 (ex x m)
      fun h => opt.1.2.1 x m (TrioNext.law.trans g.1 h)
  obtain ⟨ys,play,len,seen⟩ := Slot.replay (I:=Image k C V L)
    (fun h => price large size h) (fun h l => JointQuiet.Image.reflect a h l) opt.1.2.2 has paid
  refine ⟨_,play,len,?_⟩
  intro p m
  obtain ⟨x,l,h⟩ := seen p m
  exact ⟨imageLate a h (opt.2.1 x (.tail _ l)).1.1,fun _ => avoid a h⟩

theorem affordable (eq : k = leaves-1) (large : 2*Trio.initial ≤ s)
    (prior : ∀ x ∈ pre, Marked k x)
    (opt : Opt s (TrioNext.Live (Permit k) pre) (y::xs)) (miss : ¬ Marked k y)
    (ex : ∀ p ∈ xs, ¬ Match ![J k,J k,J k] p)
    (live : TrioNext.Live (Permit k) pre z) (mark : Marked k z) : cost z ≤ s := by
  by_contra! more
  have hk : 6 ≤ k := by subst k; decide
  have t : Trio.initial = 3*k+8 := by subst k; decide
  have h := low eq large prior opt
  obtain ⟨C,V,L,a,g⟩ := orient hk (opt.2.1 y (.head _)).1 h miss
  obtain ⟨ws,init,len,stay⟩ := MarkedTrim.reserve hk (by omega : 3*k+9 ≤ s) more mark
  have fit : s/3 + ((up C).n+2*(J k).n+1) ≤ s+ws.length := by
    rw [jSize,upSize]
    have size := opt.1.1
    rw [g.price] at size
    have l : (A k).n ≤ V.n := ProfileTrees.mono (h.map g.1 1)
    have r : (A k).n ≤ L.n := ProfileTrees.mono (h.map g.1 2)
    rw [aSize] at l r
    omega
  obtain ⟨us,beg,n,facts⟩ := filler large (ProfileTrees.law.trans a.high (upIn _))
    (high _ _) fit
  have good (u) (m : u ∈ us) : Later k u := by
    obtain ⟨all,W,rfl⟩ := facts u m
    exact above hk all (a.quiet.up hk) (MixedWarm.kitX hk).bn
  have paid : s+1+3*s ≤ s+ws.length+us.length := by
    have := MarkedPay.pay large
    omega
  obtain ⟨ys,play,size,ok⟩ := replay (by omega) a g opt ex paid
  have tail : Play (s+ws.length) (us++ys) := by
    apply DecimalExchange.join beg play
    intro u m v l
    obtain ⟨_,W,rfl⟩ := facts u m
    exact (ok v l).2 W
  have later : ∀ v ∈ us++ys, Later k v :=
    List.forall_mem_append.mpr ⟨good,fun v l => (ok v l).1⟩
  have joined := DecimalExchange.join init tail
    (fun u m v l e => (later v l).2 ((stay u m).2.1.map e))
  have front : ∀ u ∈ ws, TrioNext.Live (Permit k) pre u := by
    intro u m
    obtain ⟨three,_,e⟩ := stay u m
    exact ⟨⟨three,fun h => live.1.2 (TrioNext.law.trans h e)⟩,
      fun p l h => live.2 p l (TrioNext.law.trans h e)⟩
  have cap := opt.2.2 _ joined
    (List.forall_mem_append.mpr ⟨front,fun v l => allowed prior (later v l)⟩)
  simp only [List.length_append,List.length_cons] at cap
  omega

#print axioms orient
#print axioms replay
#print axioms affordable
end TreeThree.MarkedCut
end
