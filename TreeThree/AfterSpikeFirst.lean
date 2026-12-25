import TreeThree.AfterSpikeReplay
import TreeThree.AfterSpikeSupply

/-! Any shortest arm other than the double elongation gives a longer alternative. -/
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
open MiddleSingle (Large)
open StrictSeeds (spike form)
open MixPair (pack packSize)
open Inside (Rest)
open TrioNext (Opt)
variable {n s : Nat} {A C T V W U X Y : Tree 1} {x y z : Trio} {xs : List Trio}

theorem excludeSeed (eq : n+1 = leaves-1) (opt : Opt (3*(n+4)+3) (Rest n) (x::xs))
    {i : Fin 4} (nz : i ≠ 0) (c : Big (n+1) C) (sc : C.n = n+6)
    (start : Both x (row (n+1) (form n i) C)) : False := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  have b : Base n (form n i) C :=
    ⟨hn,StrictSeeds.valid hn i,c,StrictSeeds.size n i,sc,
      fun e => nz (StrictSeeds.distinct hn (i:=0) e).symm⟩
  obtain ⟨us,legal,len,ok⟩ := supply eq nz
  apply cannot b opt start legal len
  intro y m
  obtain ⟨h,T,V,rfl,t,v⟩ := ok _ m
  refine ⟨h,⟨_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,.inr t.2.2.1,.inr v.2.2.1,
    fun e => Nat.not_le_of_lt t.2.2.2 (ProfileTrees.mono e),
    fun e => Nat.not_le_of_lt v.2.2.2 (ProfileTrees.mono e)⟩,?_⟩
  intro e
  rcases PairStart.compare (by omega) t.1 v.1 e with u|u
  · exact t.2.1 u.1
  exact v.2.1 u.1

theorem small (eq : n+1 = leaves-1) (opt : Opt (3*(n+4)+3) (Rest n) (x::xs))
    (g : Both x (row (n+1) T V)) (t : Big (n+1) T) (v : Big (n+1) V)
    (st : T.n = n+5) (sv : V.n = n+6) :
    Both x (row (n+1) (spike n) V) := by
  obtain ⟨i,u,w⟩ := StrictSeeds.cover t (by omega)
  have a : Both x (row (n+1) (form n i) V) :=
    ⟨TrioNext.law.trans g.1 (MixOrder.vec (ProfileTrees.law.refl _) w (ProfileTrees.law.refl _)),
      TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) u (ProfileTrees.law.refl _)) g.2⟩
  by_cases z : i=0
  · subst i; exact a
  exact (excludeSeed eq opt z v sv a).elim

theorem common (eq : n+1 = leaves-1) (opt : Opt (3*(n+4)+3) (Rest n) (x::xs)) :
    ∃ V, Both x (row (n+1) (spike n) V) ∧ Big (n+1) V ∧ ¬ E (spike n) V ∧ V.n = n+6 := by
  obtain ⟨T,V,g,t,v,no,h⟩ := InsideNext.price (by unfold leaves at eq; omega) opt
  rcases h with a|a
  · exact ⟨V,small eq opt g t v a.1 a.2,v,no,a.2⟩
  have q := small eq opt (Inside.swap g) v t a.2 a.1
  refine ⟨T,q,t,?_,a.1⟩
  intro e
  exact (opt.2.1 _ (.head _)).2 (TrioNext.law.trans
    (MixOrder.vec (ProfileTrees.law.refl _) (ProfileTrees.law.refl _) e) q.2)

#print axioms excludeSeed
#print axioms small
#print axioms common
end TreeThree.AfterSpike
end
