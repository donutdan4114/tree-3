import TreeThree.SectorReplay

/-! An early choice or a later expensive high pair pays for the replay. -/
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
variable {P : Trio → Prop} {S : Tree 1 → Prop}
variable {J : Trio → Prop}
def Supply (t : Nat) (P J : Trio → Prop) :=
  ∃ ws, Play t ws ∧ reserve ≤ ws.length ∧ ∀ u ∈ ws, P u ∧ J u

def Shrink (n : Nat) (P J : Trio → Prop) :=
  ∀ {x s}, P x → J x → 4*(n+8) ≤ s → s < cost x →
    ∃ us, Play s us ∧ s ≤ us.length+4*(n+8) ∧ ∀ u ∈ us, P u ∧ J u ∧ Match u x

theorem Pivot.wait (eq : n+1 = leaves-1) (b : Pivot n s P S J A C)
    (supply : Supply t P J) (o : Opt t P (pre ++ x::xs)) (time : s = t+pre.length)
    (q : Play (2*s+4) ys) (l : ys.length = xs.length) (k : ∀ y ∈ ys, Prepared n P J A C y) :
    reserve ≤ 2*pre.length + t + 3 := by
  obtain ⟨ws,p,len,h⟩ := supply
  change reserve ≤ ws.length at len
  have := reserveSize eq
  by_contra bad
  have pay : 2*s+4 ≤ t+ws.length := by omega
  have play := DecimalExchange.join p (TreeResearch.relax q pay) (by
    intro w i y j e
    exact (k y j).2.1 (b.upper (h w i).2 e (k y j).1))
  have cap := o.2.2 _ play (List.forall_mem_append.mpr
    ⟨fun w i => (h w i).1,fun y i => (k y i).1⟩)
  simp only [List.length_append,List.length_cons] at cap
  omega

theorem Pivot.allow (b : Pivot n s P S J A C) (m : ∀ u ∈ pre, P u)
    (early : ∀ u ∈ pre, ¬ Reach n A u) (w : Big (n+1) W) :
    TrioNext.Live P pre (row (n+1) A W) :=
  ⟨b.free b.a w b.outside,fun u i e => early _ i (entered b.hn b.a w (b.base (m u i)) e)⟩

theorem Moved.live (b : Pivot n s P S J A C) (m : ∀ u ∈ pre, P u)
    (early : ∀ u ∈ pre, ¬ Reach n A u) (a : TrioNext.Live P pre x)
    (h : Moved P J n A C x y) : TrioNext.Live P pre y := by
  cases h with
  | keep _ _ _ => exact a
  | send _ t v _ _ => exact b.allow m early (boxBig b.hn b.c t v)


theorem Pivot.affordable (eq : n+1 = leaves-1) (b : Pivot n s P S J A C) (large : 20*(n+8) ≤ s)
    (sh : Shrink n P J) (o : Opt s (TrioNext.Live P pre) (x::xs))
    (m : ∀ u ∈ pre, P u) (early : ∀ u ∈ pre, ¬ Reach n A u)
    (q : Play (2*s+4) ys) (l : ys.length = xs.length) (k : ∀ y ∈ ys, Prepared n P J A C y)
    (live : ∀ y ∈ ys, TrioNext.Live P pre y)
    (i : z ∈ xs) (h : J z) : cost z ≤ s := by
  by_contra! bad
  have allowed := o.2.1 z (.tail _ i)
  obtain ⟨us,p,len,r⟩ := sh allowed.1 h (by omega : 4*(n+8) ≤ s) bad
  obtain ⟨fs,f,flen,j⟩ := guardFillers eq b.a b.c b.fit large
  have good (w) (a : w ∈ fs) : TrioNext.Live P pre w ∧ ¬ J w := by
    obtain ⟨W,rfl,big,_⟩ := j w a
    exact ⟨b.allow m early big,b.low (b.allow m early big).1 ⟨_,_,
      ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,b.a,big,ProfileTrees.law.refl _⟩⟩
  have pay : 2*s-4*(n+8) ≤ s+us.length := by omega
  have fee : 2*s+4 ≤ s+us.length+fs.length := by omega
  have last := DecimalExchange.join (TreeResearch.relax f pay) (TreeResearch.relax q fee)
    (fun w a y d => (k y d).2.2 w (j w a))
  have all (y) (a : y ∈ fs++ys) : TrioNext.Live P pre y ∧ ¬ J y := by
    rcases List.mem_append.mp a with d|d
    · exact good _ d
    exact ⟨live _ d,(k y d).2.1⟩
  have play := DecimalExchange.join p last (by
    intro u a y d e
    exact (all y d).2 (b.upper (r u a).2.1 e (all y d).1.1))
  have cap := o.2.2 _ play (List.forall_mem_append.mpr ⟨fun u a =>
    ⟨(r u a).1,fun v d e => allowed.2 v d (TrioNext.law.trans e (r u a).2.2)⟩,
    fun y a => (all y a).1⟩)
  simp only [List.length_append,List.length_cons] at cap
  omega

#print axioms Pivot.wait
#print axioms Pivot.allow
#print axioms Moved.live
#print axioms Pivot.affordable
end TreeThree.AfterSpike
end
