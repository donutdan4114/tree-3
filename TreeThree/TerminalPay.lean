import TreeThree.TerminalMove
import TreeThree.TerminalFill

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

open TrioNext (Live)

def LastSlot.Output (n : Nat) (A T : Tree 1) (x : Trio) :=
  TopTail n A T x ∧ ∃ V, x = row (n+1) T V ∧ Big (n+1) V

theorem LastSlot.protect (b : LastSlot n s A T C) (m : TopTail n A T x)
    (no : ¬ Reach n T x) (k : Output n A T y) : ¬ Match x y := by
  obtain ⟨_,V,rfl,v⟩ := k
  exact fun e => no (entered b.hn b.t v (m.remains b.hn) e)

theorem LastSlot.affordable (b : LastSlot n s A T C) (large : 20*(n+8) ≤ s)
    (sh : Shrink n (TopTail n A T) (fun x => ¬ Reach n T x))
    (o : Opt s (Live (TopTail n A T) pre) (x::xs))
    (m : ∀ u ∈ pre, TopTail n A T u) (early : ∀ u ∈ pre, ¬ Reach n T u)
    (q : Play (2*s+5) ys) (l : ys.length = xs.length)
    (k : ∀ y ∈ ys, Output n A T y ∧ ∃ u ∈ xs, TopImage n T (fork (m0 n) C) u y)
    (i : z ∈ xs) (h : ¬ Reach n T z) : cost z ≤ s := by
  by_contra! bad
  have allowed := o.2.1 z (.tail _ i)
  obtain ⟨us,p,len,r⟩ := sh allowed.1 h (by omega : 4*(n+8) ≤ s) bad
  obtain ⟨g,no,fit⟩ := b.guard
  obtain ⟨fs,f,flen,j⟩ := terminalFill b.hn b.t b.tf b.miss g no (left _ _) fit large
  have pay : 2*s-4*(n+8) ≤ s+us.length := by omega
  have fee : 2*s+5 ≤ s+us.length+fs.length := by omega
  have last := DecimalExchange.join (TreeResearch.relax f pay) (TreeResearch.relax q fee) (by
    intro w a y d
    obtain ⟨u,_,hit⟩ := (k y d).2
    exact (j w a).2.2 u y hit)
  have all (y) (a : y ∈ fs++ys) : Output n A T y := by
    rcases List.mem_append.mp a with d|d
    · exact ⟨(j y d).1,(j y d).2.1⟩
    exact (k y d).1
  have play := DecimalExchange.join p last (fun u a y d =>
    b.protect (r u a).1 (r u a).2.1 (all y d))
  have cap := o.2.2 _ play (List.forall_mem_append.mpr ⟨fun u a =>
    ⟨(r u a).1,fun v d e => allowed.2 v d (TrioNext.law.trans e (r u a).2.2)⟩,
    fun y a => ⟨(all y a).1, fun v d => b.protect (m v d) (early v d) (all y a)⟩⟩)
  simp only [List.length_append,List.length_cons] at cap
  omega


#print axioms LastSlot.protect
#print axioms LastSlot.affordable
end TreeThree.AfterSpike
end
