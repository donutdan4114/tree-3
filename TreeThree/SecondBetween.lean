import TreeThree.SecondLift

/-! Interpolating between comparable Pair or Three moves and proving
that even at the minimum allowance the second move uses its full budget. -/
noncomputable section
namespace TreeThree.Second
open TreeResearch TrioNext TagTail
open QuadPhase (Trio Match cost)
open ProfileTrees (E)
variable {x y : Trio} {ys : List Trio} {P : Trio → Prop} {b t : Nat}

/-- Increase a strictly growing arm by one vertex inside its matched target.
In Pair the singleton is forced to match the singleton. -/
theorem between (r : Rule P b) (px : P x) (py : P y) (f : Match x y)
    (lt : cost x < cost y) : ∃ z, TagPeak.Lift P x z ∧ Match z y := by
  obtain ⟨g,inj,h⟩ := f
  have grows : ∃ i, (x i).n < (y (g i)).n := by
    by_contra! le
    let p := Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩
    have sum : (∑ i, (y (p i)).n) ≤ ∑ i, (x i).n :=
      Finset.sum_le_sum (fun i _ => le i)
    rw [Equiv.sum_comp p (fun i => (y i).n)] at sum
    apply (not_le_of_lt lt)
    simpa [Fin.sum_univ_succ,cost,Nat.add_assoc] using sum
  obtain ⟨i,hi⟩ := grows
  have big : 3 ≤ (x i).n := by
    rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨k,hk,all⟩ := px
      obtain ⟨l,hl,_⟩ := py
      obtain ⟨j,eq⟩ := Finite.surjective_of_injective inj l
      have bound := ProfileTrees.mono (h j)
      rw [eq,hl] at bound
      have same : j = k := by
        by_contra ne
        have := all j ne
        omega
      apply all i
      intro e
      rw [e,←same,eq,hl] at hi
      rw [same,hk] at hi
      omega
    exact px i
  obtain ⟨a⟩ := h i
  obtain ⟨B,sz,into,out,_⟩ := MarkedPruning.interpolate a
    (show (x i).n ≤ (x i).n + 1 from Nat.le_succ _) hi
  refine ⟨_,SecondLift.liftAt r px big sz ⟨into⟩,g,inj,?_⟩
  intro j
  by_cases e : j = i
  · subst j
    simpa [put] using (show E B (y (g i)) from ⟨out⟩)
  simpa [put,e] using h j

/-- Below the second allowance, one of two extensions still avoids the
first move. Such an affordable survivor would have to occur in the tail,
contradicting legality of its first move. -/
theorem secondCost (r : Rule P b) (opt : Opt t P (x::y::ys)) : cost y = t+1 := by
  have hx := TagPeak.full r opt.maxed (.head _) (TagPeak.headReady opt)
  have tail : Opt (t+1) (Live P [x]) (y::ys) := Opt.suffix (pre:=[x]) opt
  apply le_antisymm tail.1.1
  by_contra! lt
  have blocked {z} (lift : TagPeak.Lift P y z) : Match x z := by
    by_contra no
    have p : Live P [x] z := ⟨lift.1,by simpa⟩
    have cz := lift.2.2
    obtain ⟨w,m,e,_⟩ := tail.maxed.initial law p (by omega)
    rcases List.mem_cons.mp m with rfl|m
    · have := TrioNext.mono e
      omega
    exact tail.1.2.1 w m (law.trans lift.2.1 e)
  obtain ⟨a,c,ha,hc,diff,both⟩ := TagPeak.witnesses r (opt.2.1 y (.tail _ (.head _)))
  have ea := blocked ha
  have ec := blocked hc
  by_cases eq : cost x = cost y
  · exact opt.1.2.1 y (.head _) (both x eq ea ec)
  have := TrioNext.mono ea
  have := ha.2.2
  exact diff (law.trans (reverseMatch ea (by omega)) ec)

#print axioms between
#print axioms secondCost
end TreeThree.Second
end
