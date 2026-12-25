import TreeThree.DelayReplay
import TreeThree.DelaySupply

/-! Bound the cost of a premature appearance, keeping the entire continuation. -/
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

/-- Keep the large power out of arithmetic normalization. -/
def reserve : Nat := 2^(1000*Trio.initial)

theorem reserveSize (eq : n+1 = leaves-1) : 100*(n+8) ≤ reserve := by
  have p : 2^60 ≤ reserve := Nat.pow_le_pow_right (by decide) (by decide : 60 ≤ 1000*Trio.initial)
  apply le_trans _ p
  unfold leaves at eq
  omega

theorem Gate.wait (eq : n+1 = leaves-1) (b : Gate n s A C)
    (o : Opt (3*(n+4)+4) (Remaining n) (pre ++ x::xs)) (time : s = 3*(n+4)+4+pre.length)
    (q : Play (2*s+4) ys) (l : ys.length = xs.length) (k : ∀ y ∈ ys, Ready n A C y) :
    reserve ≤ 2*pre.length + (3*(n+4)+4) + 3 := by
  obtain ⟨ws,p,len,h⟩ := highSupply eq b.a
  change reserve ≤ ws.length at len
  have := reserveSize eq
  by_contra bad
  have pay : 2*s+4 ≤ 3*(n+4)+4+ws.length := by omega
  have play := DecimalExchange.join p (TreeResearch.relax q pay) (by
    intro w i y j e
    exact (k y j).2.1 (High.map b.hn (h w i).2 e (k y j).1))
  have cap := o.2.2 _ play (List.forall_mem_append.mpr
    ⟨fun w i => (h w i).1,fun y i => (k y i).1⟩)
  simp only [List.length_append,List.length_cons] at cap
  omega

theorem Gate.allow (b : Gate n s A C) (m : ∀ u ∈ pre, Remaining n u)
    (early : ∀ u ∈ pre, ¬ Reach n A u) (w : Big (n+1) W) :
    TrioNext.Live (Remaining n) pre (row (n+1) A W) :=
  ⟨freeRow b.hn b.a w,fun u i e => early _ i (entered b.hn b.a.1 w (m u i) e)⟩

theorem Shift.live (b : Gate n s A C) (m : ∀ u ∈ pre, Remaining n u)
    (early : ∀ u ∈ pre, ¬ Reach n A u) (a : TrioNext.Live (Remaining n) pre x)
    (h : Shift n A C x y) : TrioNext.Live (Remaining n) pre y := by
  cases h with
  | keep _ _ => exact a
  | send _ t v _ _ => exact b.allow m early (boxBig b.hn b.c t v)

#print axioms reserveSize
#print axioms Gate.wait
#print axioms Gate.allow
#print axioms Shift.live
end TreeThree.AfterSpike
end
