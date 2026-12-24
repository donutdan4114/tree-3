import TreeThree.InsideBridge
import TreeThree.SecondCap

noncomputable section
namespace TreeThree.InsideNext
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open MiddleSingle (Large)
open StrictSeeds (spike form)
open CombLevels (Word tree)
variable {n d : Nat} {T V W U X Y : Tree 1} {x y : Trio}

open Inside (Rest)
open TrioNext (Opt)
open StrictSeeds (pair)
variable {s : Nat} {xs : List Trio}

theorem orient (h : Rest n x) :
    ∃ T V, Both x (row (n+1) T V) ∧ Big (n+1) T ∧ Big (n+1) V ∧ ¬ E (spike n) V := by
  obtain ⟨T,V,g,t,v,_⟩ := h.1.1.orient
  obtain ⟨l,r⟩ := (MiddleSingle.tall g).mp h.1.2
  by_cases m : E (spike n) V
  · refine ⟨V,T,Inside.swap g,⟨v,r⟩,⟨t,l⟩,fun a => ?_⟩
    exact h.2 (TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) a m) g.2)
  exact ⟨T,V,g,⟨t,l⟩,⟨v,r⟩,m⟩

theorem full (hn : 5 ≤ n) (opt : Opt s (Rest n) (x::xs)) : cost x = s := by
  apply le_antisymm opt.1.1
  by_contra! lt
  obtain ⟨T,V,g,t,v,a⟩ := orient (opt.2.1 _ (.head _))
  have z : Big (n+1) (up T) :=
    ⟨JointWarm.Middle.raise (by omega) t.1,by rw [upSize]; have := t.2; omega⟩
  have r := (Inside.rest hn _ _ z v).mpr (.inr a)
  have e : Match x (row (n+1) (up T) V) := TrioNext.law.trans g.1
    (MixOrder.vec (ProfileTrees.law.refl _) (upIn T) (ProfileTrees.law.refl _))
  have q : cost (row (n+1) (up T) V) = cost x+1 := by
    rw [g.price,row,cost3,upSize]
    omega
  exact SecondCap.noExtension opt r (by omega) e (by omega)

theorem price (hn : 5 ≤ n) (opt : Opt (3*(n+4)+3) (Rest n) (x::xs)) :
    ∃ T V, Both x (row (n+1) T V) ∧ Big (n+1) T ∧ Big (n+1) V ∧ ¬ E (spike n) V ∧
      (T.n = n+5 ∧ V.n = n+6 ∨ T.n = n+6 ∧ V.n = n+5) := by
  obtain ⟨T,V,g,t,v,a⟩ := orient (opt.2.1 _ (.head _))
  have h := full hn opt
  rw [g.price,bSize] at h
  have := t.2
  have := v.2
  exact ⟨T,V,g,t,v,a,by omega⟩

#print axioms orient
#print axioms full
#print axioms price
end TreeThree.InsideNext
end
