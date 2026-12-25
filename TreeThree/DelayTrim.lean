import TreeThree.DelayHigh

/-! A high surviving pair under the first two omissions can be trimmed
to strictly decreasing prices while retaining all high witnesses. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open UnaryWarm (bSize cost3)
open QuadPhase (Trio Match Play cost)
open PairStart (Big row)
open Inside (markerSizes)
variable {n s : Nat} {A T : Tree 1} {x : Trio}

/-- Keep a generator, or one vertex more than the distinguished arm. -/
private theorem trimArm (hn : 5 ≤ n) (a : Small n A)
    (t : Big (n+1) T) (o : Over n A T) :
    ∃ U, Big (n+1) U ∧ Over n A U ∧ U.n ≤ n+8 ∧ E U T := by
  rcases o with e|e|⟨⟨e⟩,large⟩
  · exact ⟨_,spikeBig hn,.inl (ProfileTrees.law.refl _),
      by rw [spikeSize]; omega,e⟩
  · exact ⟨_,(InsideWarm.markers hn).2.1,.inr (.inl (ProfileTrees.law.refl _)),
      by rw [(markerSizes n).2.1]; omega,e⟩
  obtain ⟨U,sz,f,g,_⟩ := MarkedPruning.interpolate e (Nat.le_succ A.n) large
  have low := a.1.2
  have hi := a.2.2
  exact ⟨U,⟨⟨ProfileTrees.law.trans a.1.1.1 ⟨f⟩,
    fun h => t.1.2 (ProfileTrees.law.trans h ⟨g⟩)⟩,by omega⟩,
    .inr (.inr ⟨⟨f⟩,by omega⟩),by omega,⟨g⟩⟩

theorem trim (hn : 5 ≤ n) (a : Small n A) (m : Remaining n x)
    (h : High n A x) (lo : 4*(n+8) ≤ s) (gt : s < cost x) :
    ∃ us, Play s us ∧ s ≤ us.length+4*(n+8) ∧
      ∀ u ∈ us, Remaining n u ∧ High n A u ∧ Match u x := by
  have hk : 6 ≤ n+1 := by omega
  obtain ⟨T,V,g,t,v,l,r⟩ := h
  obtain ⟨T',t',l',p,e⟩ := trimArm hn a t l
  obtain ⟨V',v',r',q,f⟩ := trimArm hn a v r
  let y := row (n+1) T' V'
  have b := PairStart.ok hk t' v'
  have h' : High n A y :=
    ⟨_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,t',v',l',r'⟩
  have hit : Match y x :=
    TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) e f) g.2
  have price : cost y ≤ 4*(n+8) := by unfold y; rw [row,cost3,bSize]; omega
  have top := m.1.1
  obtain ⟨z,zs,play,_,len,all⟩ := MarkedTrim.chain (MiddleCut.productThree hk top.1.1)
    (MiddleCut.productThree hk b.1.1) hit (price.trans lo) gt.le
  unfold y at price
  refine ⟨z::zs,play,by omega,?_⟩
  intro u k
  obtain ⟨_,i,j,_⟩ := all u k
  have pairs : MiddleCut.Pairs (n+1) u :=
    ⟨MiddleCut.between hk b.1.1 top.1.1 i j,fun d => top.1.2 (d.map j)⟩
  have live : Remaining n u :=
    ⟨⟨⟨pairs,b.2.map i⟩,fun w => m.1.2 (TrioNext.law.trans w j)⟩,
      fun w => m.2 (TrioNext.law.trans w j)⟩
  exact ⟨live,h'.map hn i live,j⟩

#print axioms trim
end TreeThree.AfterSpike
end
