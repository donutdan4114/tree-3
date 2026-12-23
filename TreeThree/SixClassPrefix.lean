import TreeThree.SixGoal

/-! For any legal colour prefix beginning with a pure zero tree,
the five comparisons with the optimum all have the same winners. -/
namespace TreeThree.SixClass.Prefix
open TreeResearch GlobalExchange MultiOrder CombLevels
open Small (Bi E hit)
open StandardTree (Permit)
open Opening (Game)
open OpeningLift (wide anyTree)
open BinarySplit (v high low)
open FriedmanOrderBridge (TREE)
open MustPlay (remaining)

structure Ready (xs : List Bi) : Prop where
  legal : TreeLegal 2 xs
  marked : Permit hit xs
  first : ∃ x tail, xs = x::tail ∧ Only 0 x

/-- First unused turn after the chosen prefix and a longest extension. -/
noncomputable def clock (xs : List Bi) (A : Game) :=
  2 + xs.length + peak (2 + xs.length) (remaining A xs)

variable {xs : List Bi}

theorem cap {A : Game} (h : Ready xs) (inc : ∀ X, hit X → A X) :
    clock xs A ≤ 2 + peak 2 A := by
  obtain ⟨ys,leg,perm,len⟩ := (peakSpec (2+xs.length) (remaining A xs)).1
  have play := DecimalExchange.join h.legal leg (fun x m y n => (perm y n).2 x m)
  have lim := (peakSpec 2 A).2 _ play (by
    intro x m
    rcases List.mem_append.mp m with m|m
    · exact inc x (h.marked x m)
    exact (perm x m).1)
  rw [List.length_append,len] at lim
  unfold clock
  omega

theorem capColour (h : Ready xs) : clock xs hit ≤ W 0 := cap h (fun _ a => a)

theorem capWide (h : Ready xs) : clock xs (wide 0) ≤ v 0 :=
  Nat.le_trans (cap h (fun _ a b => a b.1)) (OpeningLift.upper 0)

theorem capFront (h : Ready xs) : clock xs (Front.allow 0) ≤ TREEn.u 0 :=
  Nat.le_trans (cap h (fun _ a b => a b.1)) (Front.upper 0)

theorem capHeight (h : Ready xs) : clock xs (Collapse.external 0) ≤ TREEn.w 0 :=
  Nat.le_trans (cap h (fun _ a b => a b.1)) (Collapse.upper 0)

theorem capTree (h : Ready xs) : clock xs anyTree ≤ TREE 3 + 1 := by
  rw [FriedmanOrderBridge.TREE_eq_native,OpeningEquivalence.exactOpening 2]
  have le := cap (A:=anyTree) h (fun _ _ => trivial)
  change clock xs anyTree ≤ 1 + peak 2 anyTree + 1
  omega

/-- Attach an independent one-colour block. None of the earlier
prefix terms can enter its monochrome trees. -/
private theorem advance {A B : Game} {G : TreeResearch.Tree 1 → Prop} {t u : Nat}
    (h : Ready xs) (now : t=clock xs A) (next : u=t+peak t G)
    (lim : clock xs B ≤ u)
    (inc : ∀ X, A X → B X) (accept : ∀ T, G T → B (mono 1 T))
    (safe : ∀ X, A X → ∀ T, G T → ¬ E X (mono 1 T)) :
    u=clock xs B := by
  obtain ⟨a,good,perm,len⟩ := (peakSpec (2+xs.length) (remaining A xs)).1
  obtain ⟨b,play,all,num⟩ := (peakSpec t G).1
  have start : t=2+xs.length+a.length := by rw [len]; exact now
  have mapped : TreeLegal t (b.map (mono (1 : Fin 2))) :=
    TreeResearch.transfer (mono 1) (fun e => (monoOrder 1 _ _).mp e)
      (fun _ => Nat.le_refl _) play
  have joined := DecimalExchange.join good (start ▸ mapped) (by
    intro x m y n
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp n
    exact safe x (perm x m).1 T (all _ hT))
  have bound := (peakSpec (2+xs.length) (remaining B xs)).2 _ joined (by
    intro x m
    rcases List.mem_append.mp m with m|m
    · exact ⟨inc _ (perm x m).1,(perm x m).2⟩
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp m
    refine ⟨accept _ (all T hT),?_⟩
    rintro y n ⟨f⟩
    exact h.marked y n (fun i => (f.label i).symm))
  rw [List.length_append,List.length_map] at bound
  unfold clock at *
  omega

theorem toWide (h : Ready xs) (win : W 0 = clock xs hit) :
    v 0 = clock xs (wide 0) := by
  refine advance (G:=high) h win rfl (capWide h) (fun _ m a => m a.1) ?_ ?_
  · intro T m a
    have small := a.2
    rw [Collapse.flatten] at small
    exact m small
  rintro X m T _ ⟨f⟩
  exact m (fun i => (f.label i).symm)

theorem toFront (h : Ready xs) (win : v 0 = clock xs (wide 0)) :
    TREEn.u 0 = clock xs (Front.allow 0) := by
  refine advance (G:=low) h win (BinarySplit.endpoint 0) (capFront h)
    (fun _ m a => m ⟨a.1,BinarySplit.binaryOfFull a.2⟩) ?_ ?_
  · intro T m a
    have small := a.2
    rw [Collapse.flatten] at small
    exact m.2 small
  rintro X m T n ⟨f⟩
  have sub : FinalLines.E (flat X) T :=
    ⟨⟨f.f,f.inj,fun _ => Subsingleton.elim _ _,f.infimum⟩⟩
  exact m ⟨fun i => (f.label i).symm,BinaryFunding.closed sub n.1⟩

theorem toHeight (h : Ready xs) (win : TREEn.u 0 = clock xs (Front.allow 0)) :
    TREEn.w 0 = clock xs (Collapse.external 0) := by
  refine advance (G:=ThreeOrMore) h win rfl (capHeight h) ?_ ?_ ?_
  · intro X m a
    obtain ⟨s,rep,_⟩ := smallFull a.2
    exact m ⟨a.1,s,rep⟩
  · intro T m a
    have small := a.2
    rw [Collapse.flatten] at small
    exact VerifiedCombExchange.excluded m (VerifiedCombExchange.included small)
  rintro X m T n ⟨f⟩
  have sub : FinalLines.E (flat X) T :=
    ⟨⟨f.f,f.inj,fun _ => Subsingleton.elim _ _,f.infimum⟩⟩
  obtain ⟨s,rep,_⟩ := n
  exact m ⟨fun i => (f.label i).symm,OuterReserveIdeal.downward _ _ sub ⟨s,rep⟩⟩

theorem toTree (h : Ready xs) (win : TREEn.w 0 = clock xs (Collapse.external 0)) :
    TREE 3 + 1 = clock xs anyTree := by
  have eq : TREE 3 + 1 = TREEn.w 0 + peak (TREEn.w 0) TerminalAssembly.AtMostTwo := by
    rw [FriedmanOrderBridge.TREE_eq_native]
    exact TREEn.front 0
  refine advance h win eq (capTree h) (fun _ _ => trivial) (fun _ _ => trivial) ?_
  rintro X m T n ⟨f⟩
  have sub : FinalLines.E (flat X) T :=
    ⟨⟨f.f,f.inj,fun _ => Subsingleton.elim _ _,f.infimum⟩⟩
  obtain ⟨s,rep,_⟩ := smallFull n
  exact m ⟨fun i => (f.label i).symm,VerifiedCombExchange.isSmall
    (OuterReserveIdeal.downward _ _ sub ⟨s,rep⟩)
    (VerifiedCombExchange.down _ _ sub (VerifiedCombExchange.included n))⟩

private theorem initial {p a b : List Bi} (eq : xs++a=p++b) (len : xs.length ≤ p.length) :
    ∃ tail, p = xs ++ tail := by
  have e : xs++a = p.take xs.length ++ (p.drop xs.length ++ b) := by
    rw [←List.append_assoc,List.take_append_drop,eq]
  have first := List.append_inj_left e (by rw [List.length_take,Nat.min_eq_left len])
  exact ⟨p.drop xs.length,(List.take_append_drop xs.length p).symm.trans
    (congrArg (fun z => z ++ p.drop xs.length) first.symm)⟩

/-- The first pure zero term fixes the colour orientation in a longest
completion. Hence the same literal prefix wins the colour game. -/
theorem toColour (h : Ready xs) (win : TREE 3 + 1 = clock xs anyTree) :
    W 0 = clock xs hit := by
  obtain ⟨ys,leg,perm,len⟩ := (peakSpec (2+xs.length) (remaining anyTree xs)).1
  have play := DecimalExchange.join h.legal leg (fun x m y n => (perm y n).2 x m)
  have opt : 1+(xs++ys).length=StandardTree.TREE 3 := by
    rw [FriedmanOrderBridge.TREE_eq_native] at win
    rw [List.length_append,len]
    unfold clock at win
    omega
  obtain ⟨c,p,y,rest,e,ok,allowed,n,_⟩ := Blocks.all (r:=0) play opt
  change (xs++ys).map (paint c 1) = p++y::rest at e
  have bound : xs.length ≤ p.length := by
    have le := (peakSpec 2 hit).2 xs h.legal h.marked
    change 2+p.length=2+peak 2 hit at n
    omega
  have fixed : c=1 := by
    obtain ⟨x,tail,rfl,pure⟩ := h.first
    cases p with
    | nil => simp at bound
    | cons q qs =>
      apply Classical.byContradiction
      intro ne
      have zero : c=0 := (OpeningMark.bit c).resolve_right ne
      subst c
      have blue := (paintOnly 0 1 0 x).mpr pure
      rw [swapFirst] at blue
      rw [List.cons_append,List.map_cons,List.cons_append] at e
      exact allowed q (.head _) ((List.cons.inj e).1 ▸ blue)
  have keep : paint c 1 = id := by
    rw [fixed]
    funext X
    have labels : (fun i => swap 1 1 (X.colour i))=X.colour := by
      funext i
      unfold swap
      by_cases m : X.colour i=1 <;> simp [m]
    unfold paint
    rw [labels]
    rfl
  rw [keep,List.map_id] at e
  obtain ⟨tail,rfl⟩ := initial e bound
  have best : Phase.Best 2 hit (xs++tail) := by
    change 2+(xs++tail).length=2+peak 2 hit at n
    exact ⟨ok,allowed,Nat.add_left_cancel n⟩
  have next := (MustPlay.suffix best).2.2
  rw [List.length_append,next,←Nat.add_assoc] at n
  exact n.symm

theorem iff (h : Ready xs) :
    (v 0 = clock xs (wide 0) ↔ W 0 = clock xs hit) ∧
    (TREEn.u 0 = clock xs (Front.allow 0) ↔ W 0 = clock xs hit) ∧
    (TREEn.w 0 = clock xs (Collapse.external 0) ↔ W 0 = clock xs hit) ∧
    (TREE 3 + 1 = clock xs anyTree ↔ W 0 = clock xs hit) := by
  have fromWide := fun e => toColour h (toTree h (toHeight h (toFront h e)))
  have fromFront := fun e => toColour h (toTree h (toHeight h e))
  have fromHeight := fun e => toColour h (toTree h e)
  exact ⟨⟨fromWide,toWide h⟩,⟨fromFront,fun e => toFront h (toWide h e)⟩,
    ⟨fromHeight,fun e => toHeight h (toFront h (toWide h e))⟩,
    ⟨toColour h,fun e => toTree h (toHeight h (toFront h (toWide h e)))⟩⟩

#print axioms iff
end TreeThree.SixClass.Prefix
