import TreeThree.FifthFull

/-! A single choice of turns four and five maximizing the colour game
attains all five clocks, including the full length. Each clock is an
exact maximum of two residual lengths at turn six. -/
namespace TreeThree.Fifth
open TreeResearch GlobalExchange MultiOrder CombLevels
open Small (Bi E hit)
open DGoal (F L memberF memberL)
open Opening (Game after score)
open OpeningLift (wide anyTree)
open OpeningHC (D)
open DFour (Wins)
open BinarySplit (v high)
open FriedmanOrderBridge (TREE)

variable {p Y : Bi}

theorem member (h : Follow p Y) : p ∈ DFour.menu := by
  rcases (ok h).1 with rfl|rfl
  · exact memberF
  exact memberL

theorem clock (h : Follow p Y) (w : Wins p) :
    W 0 = 6 + value hit p Y := by
  rw [Wins,exactResidual h] at w
  omega

theorem capFirst {A : Game} (h : Follow p Y) (inc : ∀ T, hit T → A T) :
    1 + value A p Y ≤ DFour.nextAt A p := by
  obtain ⟨_,legal,size⟩ := ok h
  obtain ⟨xs,good,perm,len⟩ := (peakSpec 6 (allowed A p Y)).1
  have play : TreeLegal 5 (Y::xs) := ⟨size.le,fun _ m => (perm _ m).2,good⟩
  have lim := (peakSpec 5 (fun T => after A D T ∧ ¬ E p T)).2 _ play (by
    intro T m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨⟨inc _ legal.1.1,legal.1.2⟩,legal.2⟩
    exact (perm _ m).1)
  rw [List.length_cons,len] at lim
  rw [Nat.add_comm]
  exact lim

theorem cap {A : Game} (h : Follow p Y) (inc : ∀ T, hit T → A T) :
    2 + value A p Y ≤ score A D := by
  have bound := DFour.capAt (member h) inc
  have first := capFirst h inc
  omega

private theorem hitSafe (X : Bi) (h : hit X) (T : TreeResearch.Tree 1) :
    ¬ E X (mono 1 T) := by
  rintro ⟨f⟩
  exact h (fun i => (f.label i).symm)

/-- Extend an optimal turn-six residual by a one-colour block. All four
earlier two-colour trees contain zero and stay out of the extension. -/
private theorem grow {A B : Game} {G : TreeResearch.Tree 1 → Prop} {t : Nat}
    (h : Follow p Y) (eq : t = 6 + value A p Y)
    (inc : ∀ X, A X → B X) (accept : ∀ T, G T → B (mono 1 T))
    (safe : ∀ X, A X → ∀ T, G T → ¬ E X (mono 1 T)) :
    t + peak t G ≤ 6 + value B p Y := by
  obtain ⟨_,_,first,second,_⟩ := Pairs.valid OpeningOne.member
  obtain ⟨xs,hx,px,lx⟩ := (peakSpec 6 (allowed A p Y)).1
  obtain ⟨ys,hy,py,ly⟩ := (peakSpec t G).1
  have start : t=6+xs.length := by rw [lx]; exact eq
  have mapped : TreeLegal t (ys.map (mono (1 : Fin 2))) :=
    TreeResearch.transfer (mono 1) (fun e => (monoOrder 1 _ _).mp e)
      (fun _ => Nat.le_refl _) hy
  have joined := DecimalExchange.join hx (start ▸ mapped) (by
    intro x m y n
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp n
    exact safe _ (px x m).1.1.1 T (py T hT))
  have bound := (peakSpec 6 (allowed B p Y)).2 _ joined (by
    intro x m
    rcases List.mem_append.mp m with a|c
    · obtain ⟨⟨⟨b,rest⟩,q⟩,y⟩ := px x a
      exact ⟨⟨⟨inc _ b,rest⟩,q⟩,y⟩
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp c
    exact ⟨⟨⟨accept _ (py T hT),hitSafe _ first T,hitSafe _ second T⟩,
      hitSafe _ (DFour.valid (member h)).2.1 T⟩,hitSafe _ (ok h).2.1.1.1 T⟩)
  rw [List.length_append,List.length_map] at bound
  unfold value
  omega

theorem atWide (h : Follow p Y) (w : Wins p) :
    v 0 = 6 + value (wide 0) p Y := by
  apply Nat.le_antisymm
  · refine grow (B:=wide 0) (G:=high) h (clock h w) (fun _ m a => m a.1)
      ?_ (fun X m T _ => hitSafe X m T)
    intro T m a
    have small := a.2
    rw [Collapse.flatten] at small
    exact m small
  have hi := cap (A:=wide 0) h (fun _ m a => m a.1)
  have := OpeningOne.joint.2.1
  omega

theorem atFront (h : Follow p Y) (w : Wins p) :
    TREEn.u 0 = 6 + value (Front.allow 0) p Y := by
  apply Nat.le_antisymm
  · refine grow (B:=Front.allow 0) (G:=OuterAbsorption.Noncomb) h (clock h w)
      (fun _ m a => m a.1) ?_ (fun X m T _ => hitSafe X m T)
    intro T m a
    have small := a.2
    rw [Collapse.flatten] at small
    exact m small
  have hi := cap (A:=Front.allow 0) h (fun _ m a => m a.1)
  have := OpeningOne.joint.2.2.1
  omega

private theorem throughHeight (h : Follow p Y)
    (front : TREEn.u 0 = 6 + value (Front.allow 0) p Y) :
    TREEn.w 0 = 6 + value (Collapse.external 0) p Y := by
  apply Nat.le_antisymm
  · refine grow (G:=ThreeOrMore) h front ?_ ?_ ?_
    · intro X hx a
      obtain ⟨s,rep,_⟩ := smallFull a.2
      exact hx ⟨a.1,s,rep⟩
    · intro T m a
      have small := a.2
      rw [Collapse.flatten] at small
      exact VerifiedCombExchange.excluded m (VerifiedCombExchange.included small)
    · intro X hx T hy e
      obtain ⟨f⟩ := e
      have sub : FinalLines.E (flat X) T :=
        ⟨⟨f.f,f.inj,fun _ => Subsingleton.elim _ _,f.infimum⟩⟩
      obtain ⟨s,rep,_⟩ := hy
      exact hx ⟨fun i => (f.label i).symm,OuterReserveIdeal.downward _ _ sub ⟨s,rep⟩⟩
  have hi := cap (A:=Collapse.external 0) h (fun _ m a => m a.1)
  have := OpeningOne.joint.2.2.2.1
  omega

theorem atHeight (h : Follow p Y) (w : Wins p) :
    TREEn.w 0 = 6 + value (Collapse.external 0) p Y :=
  throughHeight h (atFront h w)

theorem atTree (h : Follow p Y) (w : Wins p) :
    TREE 3 = 5 + value anyTree p Y := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  have low : StandardTree.TREE 3+1 ≤ 6+value anyTree p Y := by
    rw [MultiGlobal.global 0]
    exact grow h (clock h w) (fun _ _ => trivial) (fun _ _ => trivial)
      (fun X m T _ => hitSafe X m T)
  have hi := cap (A:=anyTree) h (fun _ _ => trivial)
  have eq := OpeningOne.tree
  rw [FriedmanOrderBridge.TREE_eq_native] at eq
  omega

theorem joint :
    ∃ p Y, Follow p Y ∧ Wins p ∧ W 0 = 6 + value hit p Y ∧
      v 0 = 6 + value (wide 0) p Y ∧ TREEn.u 0 = 6 + value (Front.allow 0) p Y ∧
      TREEn.w 0 = 6 + value (Collapse.external 0) p Y ∧ TREE 3 = 5 + value anyTree p Y := by
  obtain ⟨q,m,w⟩ := DFour.someWinner
  have existsY : ∃ Z, Follow q Z :=
    (DTwo.winner m w).elim (fun e => ⟨_,.inl ⟨e,rfl⟩⟩) (fun e => ⟨_,.inr ⟨e,rfl⟩⟩)
  obtain ⟨Z,h⟩ := existsY
  exact ⟨q,Z,h,w,clock h w,atWide h w,atFront h w,atHeight h w,atTree h w⟩

theorem endpoints :
    v 0 = 6 + max (value (wide 0) F chain5) (value (wide 0) L stars5) ∧
    TREEn.u 0 = 6 + max (value (Front.allow 0) F chain5) (value (Front.allow 0) L stars5) ∧
    TREEn.w 0 = 6 + max (value (Collapse.external 0) F chain5)
      (value (Collapse.external 0) L stars5) ∧
    TREE 3 = 5 + max (value anyTree F chain5) (value anyTree L stars5) := by
  obtain ⟨q,Z,h,_,_,a,b,c,e⟩ := joint
  have hf : Follow F chain5 := .inl ⟨rfl,rfl⟩
  have hl : Follow L stars5 := .inr ⟨rfl,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · have f := cap (A:=wide 0) hf (fun _ m t => m t.1)
    have l := cap (A:=wide 0) hl (fun _ m t => m t.1)
    have := OpeningOne.joint.2.1
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · have f := cap (A:=Front.allow 0) hf (fun _ m t => m t.1)
    have l := cap (A:=Front.allow 0) hl (fun _ m t => m t.1)
    have := OpeningOne.joint.2.2.1
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · have f := cap (A:=Collapse.external 0) hf (fun _ m t => m t.1)
    have l := cap (A:=Collapse.external 0) hl (fun _ m t => m t.1)
    have := OpeningOne.joint.2.2.2.1
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have f := cap (A:=anyTree) hf (fun _ _ => trivial)
  have l := cap (A:=anyTree) hl (fun _ _ => trivial)
  have := OpeningOne.tree
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem tree : TREE 3 = 5 + max (value anyTree F chain5) (value anyTree L stars5) :=
  endpoints.2.2.2

/-- A full optimum with any of the fifteen canonical fourth moves is
already optimal for the colour clock. The initial 00 fixes orientation. -/
theorem fourIff (m : p ∈ DFour.menu) :
    TREE 3 = 4 + DFour.nextAt anyTree p ↔ Wins p := by
  refine ⟨?_,DFour.atTree m⟩
  intro full
  obtain ⟨xs,good,permit,len⟩ := (peakSpec 5 (fun T => after anyTree D T ∧ ¬ E p T)).1
  obtain ⟨s1,s2,first,_,bad⟩ := Pairs.valid OpeningOne.member
  obtain ⟨s3,_,a,b⟩ := DFour.valid m
  have play : TreeLegal 2 (D.1::D.2::p::xs) := by
    refine ⟨s1.le,?_,s2.le,?_,s3.le,fun T h => (permit T h).2,good⟩
    · intro T h
      rcases List.mem_cons.mp h with rfl|h
      · exact bad
      rcases List.mem_cons.mp h with rfl|h
      · exact a
      exact (permit T h).1.2.1
    intro T h
    rcases List.mem_cons.mp h with rfl|h
    · exact b
    exact (permit T h).1.2.2
  obtain ⟨c,x,y,z,tail,q,eq,hx,_,_,win,_,hitq⟩ := Forced.two play (by
    change xs.length = DFour.nextAt anyTree p at len
    simp only [List.length_cons]
    omega)
  simp only [List.map_cons,List.cons.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  have fixed : c=1 := by
    apply Classical.byContradiction
    intro ne
    have e : c=0 := by apply Fin.ext; omega
    subst c
    have pure : Only 0 D.1 := by unfold Only; decide +kernel
    have rep := (paintOnly 0 1 0 D.1).mpr pure
    rw [swapFirst] at rep
    exact first (MultiOrder.ideal _ _ _ hx.2 rep)
  have keep : paint c 1 p = p := by
    rw [fixed]
    have labels : (fun i => swap 1 1 (p.colour i)) = p.colour := by
      funext i
      unfold swap
      by_cases m : p.colour i = 1 <;> simp [m]
    unfold paint
    rw [labels]
    rfl
  rw [keep] at hitq
  obtain ⟨ys,valid,all,num⟩ := (peakSpec 5 (fun T => after hit D T ∧ ¬ E q T)).1
  have le := (peakSpec 5 (fun T => after hit D T ∧ ¬ E p T)).2 _ valid
    (fun T h => ⟨(all T h).1,fun e => (all T h).2 (ProfileTrees.law.trans hitq e)⟩)
  change ys.length = DFour.residual q at num
  change ys.length ≤ DFour.residual p at le
  have hi : 1 + DFour.residual p ≤ score hit D := DFour.capAt m (fun _ g => g)
  have w := OpeningOne.colour
  unfold Wins at *
  omega

/-- A turn-six continuation reaches the full game exactly when its
fourth move wins the colour comparison. -/
theorem atTreeIff (h : Follow p Y) :
    TREE 3 = 5 + value anyTree p Y ↔ Wins p := by
  refine ⟨?_,atTree h⟩
  intro eq
  apply (fourIff (member h)).mp
  have lim := capFirst (A:=anyTree) h (fun _ _ => trivial)
  have hi := DFour.capAt (A:=anyTree) (member h) (fun _ _ => trivial)
  have := OpeningOne.tree
  omega

/-- The colour comparison and the comparison of unrestricted
continuations agree in both directions, so they agree on ties too. -/
theorem compare :
    (value hit F chain5 ≤ value hit L stars5 ↔
      value anyTree F chain5 ≤ value anyTree L stars5) ∧
    (value hit L stars5 ≤ value hit F chain5 ↔
      value anyTree L stars5 ≤ value anyTree F chain5) := by
  have hf : Follow F chain5 := .inl ⟨rfl,rfl⟩
  have hl : Follow L stars5 := .inr ⟨rfl,rfl⟩
  have f := (atTreeIff hf).trans DTwo.F_wins
  have l := (atTreeIff hl).trans DTwo.L_wins
  rw [exactResidual hf,exactResidual hl,tree] at f l
  omega

theorem tie :
    value hit F chain5 = value hit L stars5 ↔
      value anyTree F chain5 = value anyTree L stars5 := by
  have := compare
  omega

theorem atHeightIff (h : Follow p Y) :
    TREEn.w 0 = 6 + value (Collapse.external 0) p Y ↔ Wins p := by
  refine ⟨?_,atHeight h⟩
  intro e
  apply (atTreeIff h).mp
  have low : TREEn.w 0 + peak (TREEn.w 0) TerminalAssembly.AtMostTwo ≤
      6 + value anyTree p Y := by
    refine grow h e (fun _ _ => trivial) (fun _ _ => trivial) ?_
    intro X hx T hy m
    obtain ⟨f⟩ := m
    have sub : FinalLines.E (flat X) T :=
      ⟨⟨f.f,f.inj,fun _ => Subsingleton.elim _ _,f.infimum⟩⟩
    obtain ⟨s,rep,_⟩ := smallFull hy
    exact hx ⟨fun i => (f.label i).symm,VerifiedCombExchange.isSmall
      (OuterReserveIdeal.downward _ _ sub ⟨s,rep⟩)
      (VerifiedCombExchange.down _ _ sub (VerifiedCombExchange.included hy))⟩
  rw [←TREEn.front 0,←FriedmanOrderBridge.TREE_eq_native] at low
  change TREE 3+1 ≤ 6 + value anyTree p Y at low
  have hi := cap (A:=anyTree) h (fun _ _ => trivial)
  have := OpeningOne.tree
  omega

theorem atFrontIff (h : Follow p Y) :
    TREEn.u 0 = 6 + value (Front.allow 0) p Y ↔ Wins p :=
  ⟨fun e => (atHeightIff h).mp (throughHeight h e),atFront h⟩

theorem atWideIff (h : Follow p Y) :
    v 0 = 6 + value (wide 0) p Y ↔ Wins p := by
  refine ⟨?_,atWide h⟩
  intro e
  apply (atFrontIff h).mp
  have low : v 0 + peak (v 0) BinarySplit.low ≤ 6 + value (Front.allow 0) p Y := by
    refine grow h e (fun _ m a => m ⟨a.1,BinarySplit.binaryOfFull a.2⟩) ?_ ?_
    · intro X m a
      have small := a.2
      rw [Collapse.flatten] at small
      exact m.2 small
    intro X hx T hy m
    obtain ⟨f⟩ := m
    have sub : FinalLines.E (flat X) T :=
      ⟨⟨f.f,f.inj,fun _ => Subsingleton.elim _ _,f.infimum⟩⟩
    exact hx ⟨fun i => (f.label i).symm,BinaryFunding.closed sub hy.1⟩
  rw [←BinarySplit.endpoint] at low
  have hi := cap (A:=Front.allow 0) h (fun _ m a => m a.1)
  have := OpeningOne.joint.2.2.1
  omega

#print axioms atWideIff
#print axioms atFrontIff
#print axioms atHeightIff
#print axioms compare
#print axioms tie
#print axioms fourIff
#print axioms atTreeIff
#print axioms joint
#print axioms endpoints
#print axioms tree
end TreeThree.Fifth
