import TreeThree.AfterSpikeFour
import TreeThree.AfterSpikeTree

/-! The protected prefix pays the fixed charge. Replay the entire remaining play. -/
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

/-- Any encoder rules out the indicated opening by replacing its whole suffix. -/
theorem defeat (eq : n+1 = leaves-1) (c : Encoder n C)
    (opt : Opt (3*(n+4)+3) (Rest n) (x::xs)) (head : Both x (row (n+1) (spike n) C)) :
    False := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  obtain ⟨ws,supply,size,h⟩ := warmSupply eq
  have room : 12*(n+4)+24 ≤ (n+4)^2 := by
    have e : n+4 = 2^48 := by unfold leaves at eq; omega
    rw [e]; decide
  obtain ⟨ys,p,l,r⟩ := fourfold hn c opt.1.2.2
    (fun y m => opt.2.1 _ (.tail _ m))
    (fun y m e => opt.1.2.1 _ m (TrioNext.law.trans head.1 e))
    (t:=3*(n+4)+3+ws.length) (by omega)
  have ok : Play (3*(n+4)+3) (ws++ys) := by
    refine DecimalExchange.join supply p ?_
    intro u m y a
    obtain ⟨_,_,_,z,_,rfl⟩ := r y a
    exact z.exclude hn (h u m).2
  have bound := opt.2.2 _ ok (List.forall_mem_append.mpr
    ⟨fun u m => (h u m).1,by
      intro y a
      obtain ⟨_,_,_,z,_,rfl⟩ := r y a
      exact z.legal hn _⟩)
  rw [List.length_append,l,List.length_cons] at bound
  omega

theorem graftCase (hn : 5 ≤ n)
    (e : V = chain 3 ∨ V = up (bush 2) ∨ V = fork tip (chain 1)) :
    Nonempty (Encoder n (graft (n+1) V)) := by
  obtain ⟨a⟩ := AfterSpikeCode.terminal hn e
  obtain ⟨f,g,b⟩ := AfterSpikeCode.compile hn a
  refine ⟨⟨f,?_,fun T U _ t _ u => b T U t u⟩⟩
  intro T h m
  obtain ⟨s,l,z⟩ := g T m
  exact ⟨s,z h.1.1,l.trans (Nat.le_add_right _ _)⟩

#print axioms defeat
#print axioms graftCase
end TreeThree.AfterSpike
end
