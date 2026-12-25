import TreeThree.TerminalEighthRows
import TreeThree.SectorTrim

/-! Interpolate an expensive upper-sector pair avoiding a literal T.
Retain a background marker or a strict extension of T in each arm. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open Inside (m0 markerSizes)
open UnaryWarm (bSize cost3)
variable {n : Nat} {A T V : Tree 1}

private theorem terminalArm (hn : 5 ≤ n) (prior : Big (n+1) A ∧ Free n A ∧ A.n = n+8)
    (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) (tn : T.n = n+10)
    (v : Big (n+1) V) (l : Larger n A T V) (no : ¬ E V T) :
    ∃ W, Big (n+1) W ∧ Larger n A T W ∧ ¬ E W T ∧ W.n ≤ n+11 ∧ E W V := by
  rcases l with (h|h|h)|h
  · exact ⟨_,spikeBig hn,.inl (.inl (ProfileTrees.law.refl _)),tf.1,
      by rw [spikeSize]; omega,h⟩
  · exact ⟨_,(InsideWarm.markers hn).2.1,.inl (.inr (.inl (ProfileTrees.law.refl _))),
      tf.2,by rw [(markerSizes n).2.1]; omega,h⟩
  · exact ⟨_,prior.1,.inl (.inr (.inr (ProfileTrees.law.refl _))),
      miss,by rw [prior.2.2]; omega,h⟩
  have ne : T.n ≠ V.n := fun e => no (TrioNext.reverse h e)
  have le := ProfileTrees.mono h
  obtain ⟨e⟩ := h
  obtain ⟨W,sz,f,g,_⟩ := MarkedPruning.interpolate e (Nat.le_succ T.n) (by omega)
  exact ⟨W,⟨⟨ProfileTrees.law.trans t.1.1 ⟨f⟩,
    fun p => v.1.2 (ProfileTrees.law.trans p ⟨g⟩)⟩,by omega⟩,
    .inr ⟨f⟩,StarWarm.noSmall (by omega),by omega,⟨g⟩⟩

theorem terminalTrim (hn : 5 ≤ n) (a : Big (n+1) A) (af : Free n A) (an : A.n = n+8)
    (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) (tn : T.n = n+10) :
    Shrink n (TopTail n A T) (fun x => ¬ Reach n T x) := by
  intro x s m h lo gt
  have hk : 6 ≤ n+1 := by omega
  obtain ⟨U,V,g,u,v,_,_,hit,_,l⟩ := m.view hn
  obtain ⟨W,w,rwit,nw,p,e⟩ :=
    terminalArm hn ⟨a,af,an⟩ t tf miss tn u (.inr hit) (fun z => h ⟨_,_,g,u,v,z⟩)
  obtain ⟨Z,z,rz,nz,q,f⟩ :=
    terminalArm hn ⟨a,af,an⟩ t tf miss tn v l (fun z => h ⟨_,_,Inside.swap g,v,u,z⟩)
  let y := row (n+1) W Z
  have b := PairStart.ok hk w z
  have low : Within n (Larger n A T) y :=
    ⟨_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,w,z,rwit,rz⟩
  have sub : Match y x := TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) e f) g.2
  have price : cost y ≤ 4*(n+8) := by unfold y; rw [row,cost3,bSize]; omega
  have base := sectorSix (A:=A) (T:=T) hn
  have top := (base.base m.1.1).1.1
  obtain ⟨u,us,play,_,len,all⟩ := MarkedTrim.chain (MiddleCut.productThree hk top.1.1)
    (MiddleCut.productThree hk b.1.1) sub (price.trans lo) gt.le
  unfold y at price
  refine ⟨u::us,play,by omega,?_⟩
  intro r k
  obtain ⟨_,i,j,_⟩ := all r k
  have pairs : MiddleCut.Pairs (n+1) r :=
    ⟨MiddleCut.between hk b.1.1 top.1.1 i j,fun d => top.1.2 (d.map j)⟩
  have live := downSix m.1.1 ⟨pairs,b.2.map i⟩ j
  refine ⟨⟨⟨live,low.lift hn growLarger i (base.base live)⟩,
    fun e => m.2 (TrioNext.law.trans e j)⟩,?_,j⟩
  rintro ⟨D,C,o,d,c,subT⟩
  rcases PairStart.compare hk d c (C:=W) (D:=Z)
      (TrioNext.law.trans i o.1) with e|e
  · exact nw (ProfileTrees.law.trans e.1 subT)
  exact nz (ProfileTrees.law.trans e.2 subT)

#print axioms terminalTrim
end TreeThree.AfterSpike
end
