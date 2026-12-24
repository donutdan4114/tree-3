import TreeThree.LeastWarm
import TreeThree.LeastTrim
import TreeThree.LeastRows

/-! Moving the first occurrence of the least upper arm. -/
noncomputable section
namespace TreeThree.LeastUpper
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
variable {k s r t : Nat} {L C D W T V U : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}
variable {P : Tree 1 → Prop}

theorem Output.last (a : Domain k L P) (h : Output k L C p) : Last k L P p := by
  obtain ⟨_,_,g,l,r,_⟩ := h
  exact literal a g l r

theorem separate (a : First k L P x) (b : Last k L P y) : ¬ Match x y :=
  fun e => b.2 (a.2.map e)

theorem delayed (eq : k = leaves-1) (dom : Domain k L P) (ready : Ready k L P t)
    (opt : Opt t (Game k P) (pre++y::xs))
    (literalY : Last k L P y) : 8*(k+3) ≤ t+pre.length := by
  have hk : 6 ≤ k := by subst k; decide
  by_contra! small
  let s := t+pre.length
  obtain ⟨C,D,g,c,d,_⟩ := literalY.orient dom
  have play : Play s (y::xs) := opt.suffix.1
  have size := (TrioNext.mono g.2).trans play.1
  obtain ⟨ws,a,l,h⟩ := warm eq dom ready
  obtain ⟨paid,beats⟩ := early eq l small.le
  obtain ⟨ys,b,n,out⟩ := replay hk dom.top dom.small c d size play.2.2
    (fun p m => (opt.suffix.2.1 p (.tail _ m)).1.above dom)
    (fun p m e => play.2.1 p m (TrioNext.law.trans g.1 e))
    (r:=t+ws.length) (by unfold s; omega)
  have run := DecimalExchange.join a b (fun u m v j => separate (h u m) ((out v j).last dom))
  have cap := opt.2.2 _ run (List.forall_mem_append.mpr
    ⟨fun p m => (h p m).1,fun p m => ((out p m).last dom).1⟩)
  rw [List.length_append,n,List.length_append,List.length_cons] at cap
  have := Nat.le_mul_of_pos_left xs.length (by omega : 0 < k+1)
  omega

theorem afford (eq : k = leaves-1) (dom : Domain k L P) (large : 8*(k+3) ≤ s)
    (hi : ∀ u ∈ pre, High L u) (opt : Opt s (Live (Game k P) pre) (y::xs))
    (miss : ¬ High L y) (live : Live (Game k P) pre z) (raisedZ : High L z) :
    cost z ≤ s := by
  by_contra! more
  have hk : 6 ≤ k := by subst k; decide
  have big : L.n+2*(k+3)+1 ≤ s := by have := dom.small; omega
  obtain ⟨C,D,g,c,d,le⟩ := Last.orient dom ⟨(opt.2.1 y (.head _)).1,miss⟩
  have size := (TrioNext.mono g.2).trans opt.1.1
  obtain ⟨ws,a,l,h⟩ := reserve dom hk big ⟨live.1,raisedZ⟩ more
  obtain ⟨us,b,n,out⟩ := payRows eq dom.top dom.small large l size le c
  obtain ⟨ys,run,m,info⟩ := replay hk dom.top dom.small c d size opt.1.2.2
    (fun p j => (opt.2.1 p (.tail _ j)).1.above dom)
    (fun p j e => opt.1.2.1 p j (TrioNext.law.trans g.1 e))
    (r:=s+ws.length+us.length) (by omega)
  have tail := DecimalExchange.join b run (by
    intro u j v i e
    obtain ⟨T,V,rfl,t,w,f,h,p,q⟩ := out u j
    obtain ⟨_,_,_,_,_,safe⟩ := info v i
    exact safe T V t w f h p q e)
  have later : ∀ p ∈ us++ys, Last k L P p := by
    intro p i
    rcases List.mem_append.mp i with j|j
    · obtain ⟨T,V,rfl,t,v,_⟩ := out p j
      exact literal dom ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩ t v
    exact (info p j).last dom
  have play := DecimalExchange.join a tail (fun u j v i => separate (h u j).1 (later v i))
  have cap := opt.2.2 _ play (List.forall_mem_append.mpr
    ⟨fun p j => ⟨(h p j).1.1,fun w i e => live.2 w i (TrioNext.law.trans e (h p j).2)⟩,
     fun p j => ⟨(later p j).1,fun w i e => (later p j).2 ((hi w i).map e)⟩⟩)
  rw [List.length_append,List.length_append,m,List.length_cons] at cap
  have := Nat.le_mul_of_pos_left xs.length (by omega : 0 < k+1)
  omega

theorem split (eq : k = leaves-1) (dom : Domain k L P) (ready : Ready k L P s)
    (opt : Opt s (Game k P) xs) :
    ∃ pre tail, xs = pre++tail ∧ Opt s (First k L P) pre ∧
      Opt (s+pre.length) (Last k L P) tail ∧ 2^(1000*Trio.initial) ≤ pre.length := by
  have cut : ∃ pre tail, xs = pre++tail ∧ Opt s (First k L P) pre ∧
      Opt (s+pre.length) (Last k L P) tail := by
    apply TrioCutOpt.cut (H:=High L) (fun a b => a.map b)
      (expand dom (by subst k; decide : 6 ≤ k)) opt
    rintro pre y rest rfl hi miss z m mark
    have sub := TrioNext.Opt.suffix (pre:=pre) (tail:=y::rest) opt
    have large := delayed eq dom ready opt ⟨(sub.2.1 _ (.head _)).1,miss⟩
    exact afford eq dom large hi sub miss (sub.2.1 z (.tail _ m)) mark
  obtain ⟨pre,tail,e,a,b⟩ := cut
  obtain ⟨ws,p,l,h⟩ := warm eq dom ready
  exact ⟨pre,tail,e,a,b,l.trans (a.2.2 ws p h)⟩

#print axioms Output.last
#print axioms separate
#print axioms delayed
#print axioms afford
#print axioms split
end TreeThree.LeastUpper
end
