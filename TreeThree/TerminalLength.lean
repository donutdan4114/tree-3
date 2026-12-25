import TreeThree.TerminalSplit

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

/-- The seventh pair contributes one turn. Then comes an optimum without T
as a component. The balance is a nonempty one-tree game. -/
theorem terminalLength (eq : n+1 = leaves-1) (a : Big (n+1) A) (af : Free n A)
    (an : A.n = n+8) (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) (tn : T.n = n+10)
    (o : Opt (3*(n+4)+8) (Upper n A T) xs) :
    ∃ z pre tail, xs=z::(pre++tail) ∧ Both z (row (n+1) A A) ∧
      Opt (3*(n+4)+9) (fun x => TopTail n A T x ∧ ¬ Reach n T x) pre ∧
      Opt (3*(n+4)+9+pre.length) (fun x => TopTail n A T x ∧ Reach n T x) tail ∧
      0 < tail.length ∧ tail.length = peak (n+7+pre.length) (Family n A T) ∧
      xs.length = 1+pre.length+peak (n+7+pre.length) (Family n A T) := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  cases xs with
  | nil =>
    obtain ⟨ws,p,l,h⟩ := sevenSupply eq a af an t tf miss tn.le
    have len := l.trans (o.2.2 _ p h)
    have := reserveSize eq
    rw [List.length_nil] at len
    omega
  | cons z zs =>
    have f := seventh eq a af an t tf miss tn o
    have u : Opt (3*(n+4)+9) (TopTail n A T) zs := banSuffix o f
    obtain ⟨pre,tail,rfl,p,v⟩ := terminalSplit eq a af an t tf miss tn u
    have len := terminalRowLength hn t tf miss (by omega : n+4+T.n ≤ 3*(n+4)+9+pre.length) v
    rw [show 3*(n+4)+9+pre.length-(n+4+T.n) = n+7+pre.length by omega] at len
    refine ⟨z,pre,tail,rfl,f,p,v,?_,len,by rw [List.length_cons,List.length_append]; omega⟩
    let y := row (n+1) T (m0 n)
    have m := (InsideWarm.markers hn).2.1
    have j : TopTail n A T y := topTailFixed hn t tf miss m (InsideWarm.exclusions hn).1
      (.inl (.inr (.inl (ProfileTrees.law.refl _))))
    have r : Reach n T y :=
      ⟨_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,t,m,ProfileTrees.law.refl _⟩
    have fit : cost y ≤ 3*(n+4)+9+pre.length := by
      rw [show y = row (n+1) T (m0 n) from rfl,row,cost3,bSize,(markerSizes n).2.1]
      omega
    exact v.2.2 [y] ⟨fit,by simp,trivial⟩ (List.forall_mem_singleton.mpr ⟨j,r⟩)


#print axioms terminalLength
end TreeThree.AfterSpike
end
