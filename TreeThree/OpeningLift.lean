import TreeThree.Opening
import TreeThree.BinarySplit

/-! Each opening attaining W can be used at every later endpoint, even
for TREE(3) itself. A restriction on W therefore propagates to all of them. -/
namespace TreeThree.OpeningLift
open TreeResearch GlobalExchange MultiOrder CombLevels
open Small Pairs Opening BinarySplit
open BinaryFunding (binary)
open FriedmanOrderBridge (TREE)
open TerminalAssembly (AtMostTwo)

def wide (r : Nat) (T : TreeResearch.Tree (r+2)) :=
  ¬ (Only (designated r) T ∧ binary (flat T))

def anyTree : Game := fun _ => True

theorem upper (r : Nat) : 2 + peak 2 (wide r) ≤ v r := by
  let C := designated r
  obtain ⟨xs,hx,px,lx⟩ := (peakSpec 2 (wide r)).1
  obtain ⟨ys,hy,py,ly⟩ := (peakSpec (v r) low).1
  apply Nat.le_of_not_gt
  intro gt
  have mapped : TreeLegal (v r) (ys.map (mono C)) :=
    TreeResearch.transfer (mono C) (fun e => (monoOrder C _ _).mp e)
      (fun _ => Nat.le_refl _) hy
  have post : TreeLegal (2+xs.length) (ys.map (mono C)) := relax mapped (by omega)
  have played := DecimalExchange.join hx post (by
    intro x h y hy' e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy'
    apply px x h
    obtain ⟨f⟩ := e
    have sub : FinalLines.E (flat x) z :=
      ⟨⟨f.f,f.inj,fun _ => Subsingleton.elim _ _,f.infimum⟩⟩
    exact ⟨fun i => (f.label i).symm,BinaryFunding.closed sub (py z hz).1⟩)
  have bound := (peakSpec 2 (Front.allow r)).2 _ played (by
    intro T hT h
    rcases List.mem_append.mp hT with inx|iny
    · exact px T inx ⟨h.1,binaryOfFull h.2⟩
    · obtain ⟨U,hU,rfl⟩ := List.mem_map.mp iny
      have small := h.2
      rw [Collapse.flatten] at small
      exact (py U hU).2 small)
  rw [List.length_append,List.length_map] at bound
  have eq := Front.reduction r
  rw [BinarySplit.endpoint] at eq
  omega

theorem reduction (r : Nat) : v r = 2 + peak 2 (wide r) := by
  apply Nat.le_antisymm _ (upper r)
  let C := designated r
  obtain ⟨a,ha,pa,la⟩ := (peakSpec 2 (fun T : TreeResearch.Tree (r+2) => ¬Only C T)).1
  obtain ⟨b,hb,pb,lb⟩ := (peakSpec (W r) high).1
  have init : W r = 2 + a.length := by rw [la]; rfl
  have post : TreeLegal (W r) (b.map (mono C)) :=
    TreeResearch.transfer (mono C) (fun e => (monoOrder C _ _).mp e)
      (fun _ => Nat.le_refl _) hb
  have both := DecimalExchange.join ha (init ▸ post) (by
    intro x hx y hy
    obtain ⟨T,_,rfl⟩ := List.mem_map.mp hy
    rintro ⟨f⟩
    exact pa x hx (fun i => (f.label i).symm))
  have cap := (peakSpec 2 (wide r)).2 _ both (by
    intro T hT h
    rcases List.mem_append.mp hT with h1|h2
    · exact pa T h1 h.1
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp h2
    have small := h.2
    rw [Collapse.flatten] at small
    exact pb S hS small)
  rw [List.length_append,List.length_map] at cap
  unfold v
  omega

private theorem cap {A : Game} {b : Pair} (m : b ∈ raw) (inc : ∀ X, hit X → A X) :
    4 + score A b ≤ 2 + peak 2 A := by
  obtain ⟨size,fits,first,next,bad⟩ := valid m
  obtain ⟨xs,ok,perm,len⟩ := (peakSpec 4 (after A b)).1
  have full : TreeLegal 2 (b.1::b.2::xs) := by
    refine ⟨size.le,?_,fits.le,fun x hx => (perm _ hx).2.2,ok⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact bad
    · exact (perm _ h).2.1
  have bound := (peakSpec 2 A).2 _ full (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact inc _ first
    rcases List.mem_cons.mp h with rfl|h
    · exact inc _ next
    exact (perm x h).1)
  rw [List.length_cons,List.length_cons,len] at bound
  unfold score
  omega

private theorem grow {A B : Game} {G : TreeResearch.Tree 1 → Prop} {b : Pair} {t : Nat}
    (m : b ∈ raw) (eq : t = 4 + score A b)
    (inc : ∀ X, A X → B X) (accept : ∀ Y, G Y → B (mono 1 Y))
    (safe : ∀ X, A X → ∀ Y, G Y → ¬ E X (mono 1 Y)) :
    t + peak t G ≤ 4 + score B b := by
  obtain ⟨_,_,first,next,_⟩ := valid m
  obtain ⟨xs,hx,px,lx⟩ := (peakSpec 4 (after A b)).1
  obtain ⟨ys,hy,py,ly⟩ := (peakSpec t G).1
  have clock : t=4+xs.length := by rw [lx]; exact eq
  have mapped : TreeLegal t (ys.map (mono (1 : Fin 2))) :=
    TreeResearch.transfer (mono 1) (fun e => (monoOrder 1 _ _).mp e)
      (fun _ => Nat.le_refl _) hy
  have joined := DecimalExchange.join hx (clock ▸ mapped) (by
    intro x h y h'
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp h'
    exact safe _ (px x h).1 Y (py Y hY))
  have bound := (peakSpec 4 (after B b)).2 _ joined (by
    intro x h
    rcases List.mem_append.mp h with a|c
    · exact ⟨inc _ (px x a).1, (px x a).2⟩
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp c
    refine ⟨accept _ (py Y hY),?_,?_⟩
    · rintro ⟨f⟩
      exact first (fun i => (f.label i).symm)
    · rintro ⟨f⟩
      exact next (fun i => (f.label i).symm))
  rw [List.length_append,List.length_map] at bound
  unfold score
  omega

private theorem hitSafe (X : Bi) (h : hit X) (Y : TreeResearch.Tree 1) :
    ¬E X (mono 1 Y) := by
  rintro ⟨f⟩
  exact h (fun i => (f.label i).symm)

theorem atWide {b : Pair} (m : b ∈ raw) (opt : W 0 = 4 + score hit b) :
    v 0 = 4 + score (wide 0) b := by
  apply Nat.le_antisymm
  · refine grow (B:=wide 0) (G:=high) m opt (fun _ h a => h a.1) ?_ (fun X h Y _ => hitSafe X h Y)
    intro Y h a
    have small := a.2
    rw [Collapse.flatten] at small
    exact h small
  · rw [reduction]
    exact cap m (fun _ h a => h a.1)

theorem atFront {b : Pair} (m : b ∈ raw) (opt : W 0 = 4 + score hit b) :
    TREEn.u 0 = 4 + score (Front.allow 0) b := by
  apply Nat.le_antisymm
  · refine grow (B:=Front.allow 0) (G:=OuterAbsorption.Noncomb) m opt (fun _ h a => h a.1) ?_
      (fun X h Y _ => hitSafe X h Y)
    intro Y h a
    have small := a.2
    rw [Collapse.flatten] at small
    exact h small
  · rw [Front.reduction]
    exact cap m (fun _ h a => h a.1)

theorem atHeight {b : Pair} (m : b ∈ raw) (opt : W 0 = 4 + score hit b) :
    TREEn.w 0 = 4 + score (Collapse.external 0) b := by
  apply Nat.le_antisymm
  · refine grow (G:=ThreeOrMore) m (atFront m opt) ?_ ?_ ?_
    · intro X hx a
      obtain ⟨s,rep,_⟩ := smallFull a.2
      exact hx ⟨a.1,s,rep⟩
    · intro Y h a
      have small := a.2
      rw [Collapse.flatten] at small
      exact VerifiedCombExchange.excluded h (VerifiedCombExchange.included small)
    · intro X hx Y hy e
      obtain ⟨f⟩ := e
      have sub : FinalLines.E (flat X) Y :=
        ⟨⟨f.f,f.inj,fun _ => Subsingleton.elim _ _,f.infimum⟩⟩
      obtain ⟨s,rep,_⟩ := hy
      exact hx ⟨fun i => (f.label i).symm,OuterReserveIdeal.downward _ _ sub ⟨s,rep⟩⟩
  · rw [Collapse.height]
    exact cap m (fun _ h a => h a.1)

theorem atTree {b : Pair} (m : b ∈ raw) (opt : W 0 = 4 + score hit b) :
    TREE 3 = 3 + score anyTree b := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  have bottom : StandardTree.TREE 3+1 ≤ 4+score anyTree b := by
    rw [MultiGlobal.global 0]
    exact grow m opt (fun _ _ => trivial) (fun _ _ => trivial) (fun X h Y _ => hitSafe X h Y)
  have top := cap (A:=anyTree) m (fun _ _ => trivial)
  have e : StandardTree.TREE 3 = 1 + peak 2 anyTree := OpeningEquivalence.exactOpening 2
  omega

/-- Any sublist attaining the first endpoint has a common maximizing
opening pair for all four endpoints and the full game. -/
theorem joint {bs : List Pair} (sub : ∀ b ∈ bs, b ∈ raw)
    (opt : W 0 = 4 + best hit bs) :
    ∃ b ∈ bs, W 0 = 4 + score hit b ∧ v 0 = 4 + score (wide 0) b ∧
      TREEn.u 0 = 4 + score (Front.allow 0) b ∧
      TREEn.w 0 = 4 + score (Collapse.external 0) b ∧
      TREE 3 = 3 + score anyTree b := by
  have least : 5 ≤ W 0 := by
    have a := MultiOrder.large 0
    have e := TowerResidues.grow 250
    omega
  have some : ∃ b ∈ bs, best hit bs = score hit b := by
    by_contra bad
    have cap : best hit bs ≤ best hit bs - 1 := all_le (fun b hb => by
      have le := member (A:=hit) hb
      have no : best hit bs ≠ score hit b := fun e => bad ⟨b,hb,e⟩
      omega)
    omega
  obtain ⟨b,hb,e⟩ := some
  rw [e] at opt
  have m := sub b hb
  exact ⟨b,hb,opt,atWide m opt,atFront m opt,atHeight m opt,atTree m opt⟩

theorem witness :
    ∃ b ∈ raw, W 0 = 4 + score hit b ∧ v 0 = 4 + score (wide 0) b ∧
      TREEn.u 0 = 4 + score (Front.allow 0) b ∧
      TREEn.w 0 = 4 + score (Collapse.external 0) b ∧
      TREE 3 = 3 + score anyTree b :=
  joint (fun _ m => m) Opening.colour

#print axioms reduction
#print axioms joint
#print axioms witness
end TreeThree.OpeningLift
