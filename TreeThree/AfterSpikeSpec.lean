import TreeThree.AfterSpikeCodeTerminal
import TreeThree.AfterSpikeListExact

/-! A common interface for all seven rival restrictions. -/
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

structure Encoder (n : Nat) (C : Tree 1) where
  f : Tree 1 → Tree 1
  good : ∀ T, Big (n+1) T → Input n C T →
    Safe n (f T) ∧ Big (n+1) (f T) ∧ (f T).n ≤ 4*T.n+2*(n+4)^2
  back : ∀ T V, Big (n+1) T → Input n C T → Big (n+1) V → Input n C V →
    E (f T) (f V) → E T V
end TreeThree.AfterSpike
end
