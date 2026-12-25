import TreeThree.TerminalPay
import TreeThree.TerminalTrim
import TreeThree.TerminalCount
import TreeThree.TerminalCovers

noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project child align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize left right)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open MixPair (pack packSize)
open Inside (Rest Safe m0 m1 markerSizes)
open AfterSpikeCode (Input)
open TrioNext (Opt)
variable {n s t p q : Nat} {C T V W U X Y : Tree 1} {x y z : Trio} {xs : List Trio}

variable {A D : Tree 1} {pre tail ys : List Trio}
variable {G : Tree 1}

/-- The first pair using T itself spends the full allowance. From there
the pair game keeps a copy of T right through the end of the region. -/
theorem terminalCut (eq : n+1 = leaves-1) (a : Big (n+1) A) (af : Free n A)
    (an : A.n = n+8) (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) (tn : T.n = n+10)
    (o : Opt (3*(n+4)+9) (TopTail n A T) (pre++x::xs))
    (early : ∀ u ∈ pre, ¬ Reach n T u) (r : Reach n T x) :
    cost x = 3*(n+4)+9+pre.length ∧ ∀ y ∈ xs, Reach n T y := by
  let s := 3*(n+4)+9+pre.length
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  have tail : Opt s (TrioNext.Live (TopTail n A T) pre) (x::xs) := o.suffix
  have m : ∀ u ∈ pre, TopTail n A T u := (List.forall_mem_append.mp o.2.1).1
  obtain ⟨C,g,c,no,hit⟩ := exactSlot hn tf miss (tail.2.1 _ (.head _)).1 r
  have b : LastSlot n s A T C := by
    have price := tail.1.1
    rw [g.price,bSize] at price
    exact ⟨hn,t,tf,miss,c,no,hit,by omega⟩
  obtain ⟨ys,q,l,k⟩ := b.replay tail.1 (fun u i => (tail.2.1 u (.tail _ i)).1) g
  have large : 20*(n+8) ≤ s := by
    obtain ⟨X,Y,xx,yy,ne⟩ := terminalCovers eq a af an t tf miss tn
    obtain ⟨ws,p,len,f⟩ := eighthSupply hn t tf tn xx yy ne
    have := reserveSize eq
    have time : s = 3*(n+4)+9+pre.length := rfl
    apply Nat.le_of_not_lt
    intro bad
    have pay : 2*s+5 ≤ 3*(n+4)+9+ws.length := by omega
    have play := DecimalExchange.join p (TreeResearch.relax q pay) (by
      intro w i y j
      obtain ⟨V,rfl,v⟩ := (k y j).2.1
      exact (f w i).2 V v)
    have cap := o.2.2 _ play (List.forall_mem_append.mpr
      ⟨fun w i => (f w i).1,fun y i => (k y i).1⟩)
    simp only [List.length_append,List.length_cons] at cap
    omega
  exact b.move o rfl early g (fun y i h =>
    b.affordable large (terminalTrim hn a af an t tf miss tn) tail m early q l
      (fun z j => ⟨⟨(k z j).1,(k z j).2.1⟩,(k z j).2.2⟩) i h)


#print axioms terminalCut
end TreeThree.AfterSpike
end
