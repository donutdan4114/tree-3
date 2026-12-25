import TreeThree.SectorMain

noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open Inside (m0 markerSizes)
open StarWarm (leaves noSmall)
open UnaryWarm (bSize cost3)
open MixPair (pack packSize)
open TrioNext (Opt)
variable {n s : Nat} {A T U V W X Y : Tree 1} {x y z : Trio} {xs : List Trio}

def TopTail (n : Nat) (A T : Tree 1) (x : Trio) :=
  Upper n A T x ∧ Ban n A A x

/-- A row with one arm avoiding the three earlier markers and taking T. -/
theorem topTailPair (hn : 5 ≤ n) (w : Big (n+1) W) (v : Big (n+1) V)
    (f : Free n W) (miss : ¬ E A W) (hit : E T W)
    (no : ¬ E (spike n) V) (r : Larger n A T V) :
    TopTail n A T (row (n+1) W V) := by
  refine ⟨upperPair hn w v f no (fun _ => miss) (.inr hit) r,?_⟩
  intro e
  exact (PairStart.compare (by omega) w v e).elim (fun t => miss t.1) (fun t => miss t.2)

theorem TopTail.view (hn : 5 ≤ n) (m : TopTail n A T x) :
    ∃ W V, Both x (row (n+1) W V) ∧ Big (n+1) W ∧ Big (n+1) V ∧
      Free n W ∧ ¬ E A W ∧ E T W ∧ ¬ E (spike n) V ∧ Larger n A T V := by
  obtain ⟨U,V,g,u,v,l,r⟩ := m.1.2
  have b := sectorSix (A:=A) (T:=T) hn
  have a : ¬ E (spike n) U := fun i => b.other m.1.1 g u v i r
  have c : ¬ E (spike n) V := fun i => b.other m.1.1 (Inside.swap g) v u i l
  by_cases h : Markers n A U
  · have no : ¬ Markers n A V := by
      intro j
      rcases h.resolve_left a with f|f <;> rcases j.resolve_left c with q|q
      · exact m.1.1.1.1.1.2 (TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) f q) g.2)
      · exact m.1.1.1.2 (TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) f q) g.2)
      · exact m.1.1.1.2 (TrioNext.law.trans
          (MixOrder.vec (ProfileTrees.law.refl _) q f) (Inside.swap g).2)
      exact m.2 (TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) f q) g.2)
    exact ⟨_,_,Inside.swap g,v,u,⟨c,fun p => no (.inr (.inl p))⟩,
      fun p => no (.inr (.inr p)),r.resolve_left no,a,l⟩
  exact ⟨_,_,g,u,v,⟨a,fun p => h (.inr (.inl p))⟩,fun p => h (.inr (.inr p)),
    l.resolve_left h,c,r⟩

/-- The fixed T row lies entirely in the residual for any admissible
partner taking at least one generator and missing the spike. -/
theorem topTailFixed (hn : 5 ≤ n) (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T)
    (v : Big (n+1) V) (no : ¬ E (spike n) V) (r : Larger n A T V) :
    TopTail n A T (row (n+1) T V) :=
  topTailPair hn t v tf miss (ProfileTrees.law.refl _) no r

theorem eighthOptions (hn : 5 ≤ n) (an : A.n = n+8) (tn : T.n = n+10)
    (m : TopTail n A T x) (p : cost x ≤ 3*(n+4)+9) :
    (∃ W, Both x (row (n+1) (m0 n) W) ∧ Big (n+1) W ∧
      Free n W ∧ ¬ E A W ∧ E T W ∧ W.n = n+11) ∨
    (∃ V, Both x (row (n+1) V T) ∧ Big (n+1) V ∧ ¬ E (spike n) V ∧
      E (m0 n) V ∧ V.n ≤ n+7) := by
  obtain ⟨W,V,g,w,v,f,miss,hit,no,l⟩ := m.view hn
  have fee := g.price
  rw [bSize] at fee
  have sz := ProfileTrees.mono hit
  have mark : E (m0 n) V := by
    rcases l with (q|q|q)|q
    · exact (no q).elim
    · exact q
    all_goals have := ProfileTrees.mono q; omega
  have low := ProfileTrees.mono mark
  have size := (markerSizes n).2.1
  by_cases same : T.n = W.n
  · have rev := TrioNext.reverse hit same
    right
    exact ⟨_,⟨TrioNext.law.trans (Inside.swap g).1
      (MixOrder.vec (ProfileTrees.law.refl _) (ProfileTrees.law.refl _) rev),
      TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) (ProfileTrees.law.refl _) hit)
      (Inside.swap g).2⟩,v,no,mark,by omega⟩
  have rev := TrioNext.reverse mark (by omega)
  left
  exact ⟨_,⟨TrioNext.law.trans (Inside.swap g).1
    (MixOrder.vec (ProfileTrees.law.refl _) rev (ProfileTrees.law.refl _)),
    TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) mark (ProfileTrees.law.refl _))
    (Inside.swap g).2⟩,w,f,miss,hit,by omega⟩

/-- Two incomparable covers of the surviving arm allow for a long
prefix avoiding all targets with a T slot. -/
theorem eighthSupply (hn : 5 ≤ n) (t : Big (n+1) T) (tf : Free n T) (tn : T.n = n+10)
    (xx : Big (n+1) X ∧ Free n X ∧ ¬ E A X ∧ E T X ∧ X.n = n+11)
    (yy : Big (n+1) Y ∧ Free n Y ∧ ¬ E A Y ∧ E T Y ∧ Y.n = n+11)
    (no : ¬ E X Y) :
    ∃ ws, Play (3*(n+4)+9) ws ∧ reserve ≤ ws.length ∧
      ∀ w ∈ ws, TopTail n A T w ∧ ∀ V, Big (n+1) V → ¬ Match w (row (n+1) T V) := by
  obtain ⟨u,f,l,h,s⟩ := xx
  obtain ⟨v,g,r,k,j⟩ := yy
  obtain ⟨vs,p,len,all⟩ := sectorWide hn
  have o := (InsideWarm.markers hn).2.1
  have a := (InsideWarm.exclusions hn).1
  have tail : Play (3*(n+4)+9+1) (vs.map (row (n+1) Y)) := by
    refine StarWarm.mapped (f:=row (n+1) Y) (i:=2*n+15) (fun e => upperCancel e) ?_ p
      (by omega)
    intro V
    rw [row,cost3,bSize]
    omega
  refine ⟨row (n+1) X (m0 n) :: vs.map (row (n+1) Y),⟨?_,?_,tail⟩,?_,?_⟩
  · rw [row,cost3,bSize,(markerSizes n).2.1]; omega
  · intro y m e
    obtain ⟨V,b,rfl⟩ := List.mem_map.mp m
    exact (PairStart.compare (by omega) v (all V b).1 e).elim
      (fun q => no q.1) (fun q => g.2 q.2)
  · rw [List.length_cons,List.length_map]; omega
  intro z m
  rcases List.mem_cons.mp m with rfl|m
  · refine ⟨topTailPair hn u o f l h a (.inl (.inr (.inl (ProfileTrees.law.refl _)))),?_⟩
    intro V b e
    exact (PairStart.compare (by omega) t b e).elim
      (fun q => noSmall (by omega : T.n < X.n) q.1) (fun q => tf.2 q.2)
  obtain ⟨W,b,rfl⟩ := List.mem_map.mp m
  have q := all W b
  refine ⟨topTailPair hn v q.1 g r k q.2.1 (.inl (.inr (.inl q.2.2.1))),?_⟩
  intro V c e
  exact (PairStart.compare (by omega) t c e).elim
    (fun p => noSmall (by omega : T.n < Y.n) p.1)
    (fun p => tf.2 (ProfileTrees.law.trans q.2.2.1 p.2))

#print axioms topTailPair
#print axioms TopTail.view
#print axioms topTailFixed
#print axioms eighthOptions
#print axioms eighthSupply
end TreeThree.AfterSpike
end
