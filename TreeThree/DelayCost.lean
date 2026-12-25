import TreeThree.DelayPay
import TreeThree.DelayFill
import TreeThree.DelayTrim
import TreeThree.DelayMove

/-! Exclude unaffordable high terms, then move the affordable ones. -/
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

theorem Gate.affordable (eq : n+1 = leaves-1) (b : Gate n s A C) (large : 20*(n+8) ≤ s)
    (o : Opt s (TrioNext.Live (Remaining n) pre) (x::xs))
    (m : ∀ u ∈ pre, Remaining n u) (early : ∀ u ∈ pre, ¬ Reach n A u)
    (q : Play (2*s+4) ys) (l : ys.length = xs.length) (k : ∀ y ∈ ys, Ready n A C y)
    (live : ∀ y ∈ ys, TrioNext.Live (Remaining n) pre y)
    (i : z ∈ xs) (h : High n A z) : cost z ≤ s := by
  by_contra! bad
  have allowed := o.2.1 z (.tail _ i)
  obtain ⟨us,p,len,r⟩ := trim b.hn b.a allowed.1 h (by omega : 4*(n+8) ≤ s) bad
  obtain ⟨fs,f,flen,j⟩ := fillers eq b.a b.c b.fit large
  have good (w) (a : w ∈ fs) : TrioNext.Live (Remaining n) pre w ∧ ¬ High n A w := by
    obtain ⟨W,rfl,big,_⟩ := j w a
    exact ⟨b.allow m early big,Reach.low b.hn b.a.2.1 ⟨_,_,
      ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,b.a.1,big,ProfileTrees.law.refl _⟩⟩
  have pay : 2*s-4*(n+8) ≤ s+us.length := by omega
  have fee : 2*s+4 ≤ s+us.length+fs.length := by omega
  have last := DecimalExchange.join (TreeResearch.relax f pay) (TreeResearch.relax q fee)
    (fun w a y d => (k y d).2.2 w (j w a))
  have all (y) (a : y ∈ fs++ys) : TrioNext.Live (Remaining n) pre y ∧ ¬ High n A y := by
    rcases List.mem_append.mp a with d|d
    · exact good _ d
    exact ⟨live _ d,(k y d).2.1⟩
  have play := DecimalExchange.join p last (by
    intro u a y d e
    exact (all y d).2 (High.map b.hn (r u a).2.1 e (all y d).1.1))
  have cap := o.2.2 _ play (List.forall_mem_append.mpr ⟨fun u a =>
    ⟨(r u a).1,fun v d e => allowed.2 v d (TrioNext.law.trans e (r u a).2.2)⟩,
    fun y a => (all y a).1⟩)
  simp only [List.length_append,List.length_cons] at cap
  omega

theorem firstReach (eq : n+1 = leaves-1)
    (o : Opt (3*(n+4)+4) (Remaining n) (pre ++ x::xs))
    (early : ∀ u ∈ pre, ¬ Reach n A u) (a : Small n A) (c : Big (n+1) C)
    (g : Both x (row (n+1) A C)) (stop : StopRule n A xs) :
    reserve ≤ 2*pre.length + (3*(n+4)+4) + 3 ∧
    cost x = 3*(n+4)+4+pre.length ∧ ∀ y ∈ xs, ¬ High n A y := by
  let t := 3*(n+4)+4+pre.length
  have m (u) (i : u ∈ pre) := o.2.1 u (List.mem_append_left _ i)
  have tail := o.suffix
  have alive (u) (i : u ∈ xs) := tail.2.1 u (.tail _ i)
  have b : Gate n t A C := by
    have p := tail.1.1
    rw [g.price,bSize] at p
    exact ⟨by unfold leaves at eq; omega,a,c,by unfold t; omega⟩
  obtain ⟨ys,q,l,k⟩ := b.play tail.1 (fun u i => (alive u i).1) g stop
  have d := b.wait eq o rfl q l (fun y i => (k y i).1)
  have live (y) (i : y ∈ ys) : TrioNext.Live (Remaining n) pre y := by
    obtain ⟨u,j,h⟩ := (k y i).2
    exact h.live b m early (alive u j)
  have := reserveSize eq
  have lt : 20*(n+8) ≤ t := by unfold t; omega
  exact ⟨d,moveHigh b o rfl early g (fun _ i h =>
    b.affordable eq lt tail m early q l (fun y j => (k y j).1) live i h)⟩

#print axioms Gate.affordable
#print axioms firstReach
end TreeThree.AfterSpike
end
