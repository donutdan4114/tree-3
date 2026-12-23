import TreeThree.DFour
import TreeThree.OpeningOne

/-! A comparison of the fifteen fourth moves in the colour game
propagates to the full game and every intermediate endpoint. -/
namespace TreeThree.DFour
open TreeResearch GlobalExchange MultiOrder CombLevels
open Small Pairs Opening OpeningLift BinarySplit
open OpeningHC (D)
open FriedmanOrderBridge (TREE)

noncomputable def nextAt (A : Game) (p : Bi) :=
  peak 5 (fun T => after A D T ∧ ¬ E p T)

theorem capAt {A : Game} {p : Bi} (m : p ∈ menu) (inc : ∀ X, hit X → A X) :
    1 + nextAt A p ≤ score A D := by
  obtain ⟨size,legal⟩ := valid m
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 5 (fun T => after A D T ∧ ¬ E p T)).1
  have play : TreeLegal 4 (p::xs) := ⟨size.le,fun _ k => (all _ k).2,ok⟩
  have h := (peakSpec 4 (after A D)).2 _ play (by
    intro T k
    rcases List.mem_cons.mp k with rfl|k
    · exact ⟨inc _ legal.1,legal.2⟩
    exact (all _ k).1)
  rw [List.length_cons,len] at h
  unfold nextAt score
  omega

private theorem hitSafe (X : Bi) (h : hit X) (Y : TreeResearch.Tree 1) :
    ¬E X (mono 1 Y) := by
  rintro ⟨f⟩
  exact h (fun i => (f.label i).symm)

private theorem grow {A B : Game} {G : TreeResearch.Tree 1 → Prop} {p : Bi} {t : Nat}
    (m : p ∈ menu) (eq : t = 5 + nextAt A p)
    (inc : ∀ X, A X → B X) (accept : ∀ Y, G Y → B (mono 1 Y))
    (safe : ∀ X, A X → ∀ Y, G Y → ¬ E X (mono 1 Y)) :
    t + peak t G ≤ 5 + nextAt B p := by
  obtain ⟨_,_,first,second,_⟩ := Pairs.valid OpeningOne.member
  obtain ⟨xs,hx,px,lx⟩ := (peakSpec 5 (fun T => after A D T ∧ ¬ E p T)).1
  obtain ⟨ys,hy,py,ly⟩ := (peakSpec t G).1
  have clock : t=5+xs.length := by rw [lx]; exact eq
  have mapped : TreeLegal t (ys.map (mono (1 : Fin 2))) :=
    TreeResearch.transfer (mono 1) (fun e => (monoOrder 1 _ _).mp e)
      (fun _ => Nat.le_refl _) hy
  have joined := DecimalExchange.join hx (clock ▸ mapped) (by
    intro x h y h'
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp h'
    exact safe _ (px x h).1.1 Y (py Y hY))
  have bound := (peakSpec 5 (fun T => after B D T ∧ ¬ E p T)).2 _ joined (by
    intro x h
    rcases List.mem_append.mp h with a|c
    · exact ⟨⟨inc _ (px x a).1.1,(px x a).1.2⟩,(px x a).2⟩
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp c
    exact ⟨⟨accept _ (py Y hY),hitSafe _ first Y,hitSafe _ second Y⟩,
      hitSafe _ (valid m).2.1 Y⟩)
  rw [List.length_append,List.length_map] at bound
  unfold nextAt
  omega

def Wins (p : Bi) := W 0 = 5 + residual p

theorem best_iff {p : Bi} (m : p ∈ menu) :
    Wins p ↔ ∀ q ∈ menu, residual q ≤ residual p := by
  have high : 1 + residual p ≤ score hit D := capAt m (fun _ a => a)
  rw [Wins, OpeningOne.colour]
  have splitAt := split (1 + residual p)
  constructor
  · intro h q n
    have := splitAt.mp (by omega) q n
    omega
  intro h
  have := splitAt.mpr (by intro q n; have := h q n; omega)
  omega

theorem someWinner : ∃ p ∈ menu, Wins p := by
  have lo := OpeningOne.gap
  by_contra bad
  have h : score hit D ≤ score hit D - 1 := by
    apply (split _).mpr
    intro p m
    have high : 1 + residual p ≤ score hit D := capAt m (fun _ a => a)
    have ne : W 0 ≠ 5 + residual p := fun e => bad ⟨p,m,e⟩
    rw [OpeningOne.colour] at ne
    omega
  omega

theorem atWide {p : Bi} (m : p ∈ menu) (opt : Wins p) :
    v 0 = 5 + nextAt (wide 0) p := by
  apply Nat.le_antisymm
  · refine grow (B:=wide 0) (G:=high) m opt (fun _ h a => h a.1) ?_ (fun X h Y _ => hitSafe X h Y)
    intro Y h a
    have small := a.2
    rw [Collapse.flatten] at small
    exact h small
  · have h := capAt (A:=wide 0) m (fun _ h a => h a.1)
    have := OpeningOne.joint.2.1
    omega

theorem atFront {p : Bi} (m : p ∈ menu) (opt : Wins p) :
    TREEn.u 0 = 5 + nextAt (Front.allow 0) p := by
  apply Nat.le_antisymm
  · refine grow (B:=Front.allow 0) (G:=OuterAbsorption.Noncomb) m opt (fun _ h a => h a.1) ?_
      (fun X h Y _ => hitSafe X h Y)
    intro Y h a
    have small := a.2
    rw [Collapse.flatten] at small
    exact h small
  · have h := capAt (A:=Front.allow 0) m (fun _ h a => h a.1)
    have := OpeningOne.joint.2.2.1
    omega

theorem atHeight {p : Bi} (m : p ∈ menu) (opt : Wins p) :
    TREEn.w 0 = 5 + nextAt (Collapse.external 0) p := by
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
  · have h := capAt (A:=Collapse.external 0) m (fun _ h a => h a.1)
    have := OpeningOne.joint.2.2.2.1
    omega

theorem atTree {p : Bi} (m : p ∈ menu) (opt : Wins p) :
    TREE 3 = 4 + nextAt anyTree p := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  have bottom : StandardTree.TREE 3+1 ≤ 5+nextAt anyTree p := by
    rw [MultiGlobal.global 0]
    exact grow m opt (fun _ _ => trivial) (fun _ _ => trivial) (fun X h Y _ => hitSafe X h Y)
  have hi := capAt (A:=anyTree) m (fun _ _ => trivial)
  have eq := OpeningOne.tree
  rw [FriedmanOrderBridge.TREE_eq_native] at eq
  omega

theorem joint :
    ∃ p ∈ menu, W 0 = 5 + residual p ∧ BinarySplit.v 0 = 5 + nextAt (wide 0) p ∧
    TREEn.u 0 = 5 + nextAt (Front.allow 0) p ∧
    TREEn.w 0 = 5 + nextAt (Collapse.external 0) p ∧
    TREE 3 = 4 + nextAt anyTree p := by
  obtain ⟨p,m,w⟩ := someWinner
  exact ⟨p,m,w,atWide m w,atFront m w,atHeight m w,atTree m w⟩

#print axioms best_iff
#print axioms someWinner
#print axioms joint
end TreeThree.DFour
