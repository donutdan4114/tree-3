import TreeThree.DelaySupplyArms

/-! A long sequence above the cutoff for each free arm of size at
most n+7. At the top size the square pays for the extra unit. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (up upSize)
open StarWarm (B leaves)
open UnaryWarm (bSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open Inside (m0 markerSizes)
variable {n s : Nat} {A T V W : Tree 1}

private def SupplyPair (n : Nat) (A : Tree 1) (x : Trio) :=
  Remaining n x ∧ High n A x ∧ ¬ Match (square n) x

private theorem supplyPair (hn : 5 ≤ n) (t : NextArm n A T) (w : Big (n+1) W)
    (hit : E (spike n) W) : SupplyPair n A (row (n+1) T W) := by
  have g : Both (row (n+1) T W) (row (n+1) T W) :=
    ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩
  refine ⟨(classify hn).mpr ⟨W,T,Inside.swap g,w,t.1,t.2.1.1,fun _ => t.2.1.2⟩,
    ⟨T,W,g,t.1,w,.inr (.inr ⟨t.2.2.1,by rw [t.2.2.2]; omega⟩),.inl hit⟩,?_⟩
  intro e
  exact (PairStart.compare (by omega) t.1 w (C:=m0 n) (D:=m0 n) e).elim
    (fun h => t.2.1.2 h.1) (fun h => t.2.1.2 h.2)

private theorem supplyRow (n : Nat) (T : Tree 1) (fit : n+6+(n+4+T.n) ≤ s)
    {us : List (Tree 1)} (p : TreeLegal (n+6) us) :
    Play s (us.map (row (n+1) T)) := by
  refine StarWarm.mapped (f:=row (n+1) T) (i:=n+4+T.n) ?_ ?_ p fit
  · intro U V e
    have put (X) : row (n+1) T X = TagTail.put ![B (n+1),T,T] 2 X := by
      funext j
      rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl <;> rfl
    rw [put,put] at e
    exact Second.putCancel e
  intro V
  rw [row,cost3,bSize]
  omega

private theorem mixedSupply (hn : 5 ≤ n) (a : Small n A)
    (fit : 2*n+10+A.n ≤ s) :
    ∃ ws, Play s ws ∧ 2^(1000*Trio.initial) ≤ ws.length ∧
      ∀ x ∈ ws, SupplyPair n A x := by
  obtain ⟨us,p,len,h⟩ := warmVariables hn
  have u := unaryArm hn a
  obtain ⟨T,t,no⟩ := branchArm hn a
  let start := row (n+1) (up A) (spike n)
  refine ⟨start :: us.map (row (n+1) T),⟨?_,?_,supplyRow n T
    (by rw [t.2.2.2]; omega) p⟩,by rw [List.length_cons,List.length_map]; omega,?_⟩
  · unfold start
    rw [row,cost3,bSize,upSize,spikeSize]
    omega
  · intro x m e
    obtain ⟨W,q,rfl⟩ := List.mem_map.mp m
    exact (PairStart.compare (by omega) t.1 (h W q).1 (C:=up A) (D:=spike n) e).elim
      (fun z => no z.1) (fun z => t.2.1.1 z.2)
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact supplyPair hn u (spikeBig hn) (ProfileTrees.law.refl _)
  obtain ⟨W,q,rfl⟩ := List.mem_map.mp m
  exact supplyPair hn t (h W q).1 (h W q).2.1

theorem highSupply (eq : n+1 = leaves-1) (a : Small n A) :
    ∃ ws, Play (3*(n+4)+4) ws ∧ 2^(1000*Trio.initial) ≤ ws.length ∧
      ∀ u ∈ ws, Remaining n u ∧ High n A u := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  have hi := a.2.2
  by_cases sm : A.n ≤ n+5
  · obtain ⟨us,p,len,h⟩ := warmVariables hn
    have t := unaryArm hn a
    refine ⟨_,supplyRow n (up A) (by rw [upSize]; omega) p,by rwa [List.length_map],?_⟩
    intro x m
    obtain ⟨W,q,rfl⟩ := List.mem_map.mp m
    have r := supplyPair hn t (h W q).1 (h W q).2.1
    exact ⟨r.1,r.2.1⟩
  by_cases mid : A.n ≤ n+6
  · obtain ⟨ws,p,l,h⟩ := mixedSupply (s:=3*(n+4)+4) hn a (by omega)
    exact ⟨ws,p,l,fun x m => ⟨(h x m).1,(h x m).2.1⟩⟩
  obtain ⟨ws,p,l,h⟩ := mixedSupply (s:=3*(n+4)+4+1) hn a (by omega)
  refine ⟨square n::ws,⟨?_,fun x m => (h x m).2.2,p⟩,by rw [List.length_cons]; omega,?_⟩
  · rw [square,row,cost3,bSize,(markerSizes n).2.1]
    omega
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · have valid := (InsideWarm.markers hn).2.1
    have miss := (InsideWarm.exclusions hn).1
    have over : Over n A (m0 n) := .inr (.inl (ProfileTrees.law.refl _))
    exact ⟨(remaining hn valid valid miss).mpr (fun z => (miss z).elim),
      m0 n,m0 n,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,valid,valid,over,over⟩
  exact ⟨(h x m).1,(h x m).2.1⟩

#print axioms highSupply
end TreeThree.AfterSpike
end
