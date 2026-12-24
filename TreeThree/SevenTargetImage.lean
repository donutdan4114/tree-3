import TreeThree.SevenTargetTypes

/-! Recoding after the stars and an upper extension. Orient the
possible upper arm first. In the last class it moves to the last
slot so that only the guarded fork receives the padding. -/
noncomputable section
namespace TreeThree.SevenTarget
open TreeResearch
open ProfileTrees (E)
open RayShape (bush)
open MixOrder (Both)
open FullCode (full)
open GuardPair (fork)
open StarSpare (High)
open ArmReplay (stemIn)
open StarTypes (One Two pad)
open QuadPhase (Trio Match cost)
open SevenKit (Kit row tick atIndex)
variable {r i j : Nat} {U V W T U' V' W' C L P Q : Tree 1} {x y p q : Trio} {c : Tree 1 → Tree 1}
local notation "A" => (bush (r+1))
local notation "B" => (bush (r+2))
local notation "Z" => (bush (r+3))
local notation "D" => (full (r+1) 2)

inductive Image (k : Nat) (C L : Tree 1) (c : Tree 1 → Tree 1) (x : Trio) : Trio → Prop
  | low {T U V} : Both x ![T,U,V] → ¬ E (bush (k+1)) T →
      Image k C L c x (StarTypes.low (bush (k+2)) T U V)
  | coded {W U V} : Both x ![W,U,V] → ¬ E L W → ¬ E (bush (k+2)) U → ¬ E (bush (k+2)) V →
      Image k C L c x (row c ![W,U,V])
  | raw {W U V} : Both x ![W,U,V] → E (bush (k+1)) U → E (bush (k+1)) V →
      ¬ E (bush (k+2)) U → ¬ E (bush (k+2)) V → ¬ E C U → ¬ E C V →
      Image k C L c x ![U,V,fork (bush (k+3)) W]

private theorem cycle (T U V : Tree 1) : Match ![T,U,V] ![U,V,T] := by
  refine ⟨![2,0,1],by decide,?_⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
    exact ProfileTrees.law.refl _

theorem choose (a : ¬ Match ![B,B,A] x) (b : ¬ Match ![A,C,L] x) :
    ∃ p, Image r C L c x p := by
  by_cases all : High A x
  swap
  · unfold High at all
    push_neg at all
    obtain ⟨i,m⟩ := all
    obtain ⟨U,V,h⟩ := MixOrder.orient x i
    exact ⟨_,.low h m⟩
  have miss : ¬ Match ![A,B,B] x :=
    fun h => a (TrioNext.law.trans (cycle _ _ _)
      (TrioNext.law.trans (cycle _ _ _) h))
  obtain ⟨W,U,V,h,u,v⟩ := MixOrder.twoMissing all miss
    (ProfileTrees.law.refl _) (ProfileTrees.law.refl _)
  by_cases onW : E L W
  swap
  · exact ⟨_,.coded h onW u v⟩
  have both := all.map h.1
  have left : E A U := both 1
  have right : E A V := both 2
  have ban : ¬ Match ![L,A,C] ![W,U,V] := fun e =>
    b (TrioNext.law.trans (cycle _ _ _) (TrioNext.law.trans (cycle _ _ _)
      (TrioNext.law.trans e h.2)))
  exact ⟨_,.raw h left right u v
    (fun t => ban (MixOrder.either onW (.inr ⟨right,t⟩)))
    (fun t => ban (MixOrder.vec onW left t))⟩

theorem avoid (kit : Kit r L P Q c) (m : ¬ E L W) (u : ¬ E B U) (v : ¬ E B V) :
    ∀ i, ¬ E L (![W,U,V] i) := by
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact m
  · exact kit.middle u
  exact kit.middle v

private theorem rawCompare (u : ¬ E B U') (v : ¬ E B V')
    (l : Both x ![W,U,V]) (m : Both y ![W',U',V'])
    (e : Match (pad ![U,V,fork Z W] i) (pad ![U',V',fork Z W'] j)) : Match x y := by
  obtain ⟨f,inj,t⟩ := e
  have h := t 2
  have z : E Z (pad ![U,V,fork Z W] i 2) :=
    ProfileTrees.law.trans (GuardPair.left _ _) (stemIn _ _)
  have upper := ProfileTrees.law.trans (StarWarm.more (Nat.le_succ (r+2)))
    (ProfileTrees.law.trans z h)
  have id2 : f 2 = 2 := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) (f 2) with b|b|b
    · rw [b] at upper
      exact (u upper).elim
    · rw [b] at upper
      exact (v upper).elim
    exact b
  rw [id2] at h
  apply l.wrap m (ArmReplay.stemCancel h)
  have a := t 0
  have b := t 1
  have p := inj.ne (by decide : (0:Fin 3) ≠ 1)
  have q := inj.ne (by decide : (0:Fin 3) ≠ 2)
  have s := inj.ne (by decide : (1:Fin 3) ≠ 2)
  rcases (by omega : (f 0=0 ∧ f 1=1) ∨ (f 0=1 ∧ f 1=0)) with ⟨g,k⟩|⟨g,k⟩
  · rw [g] at a
    rw [k] at b
    exact .inl ⟨a,b⟩
  rw [g] at a
  rw [k] at b
  exact .inr ⟨a,b⟩

theorem Image.separate (kit : Kit r L P Q c) (fit : E C D)
    (a : Image r C L c x p) (ok : Good r C P Q y) (j : Nat) : ¬ Match y (pad p j) := by
  intro e
  obtain ⟨s,t,u⟩ := safe e ok kit.ph kit.qh
  cases a with
  | low _ l => exact s (StarTypes.lowFacts l _ _ _ _)
  | coded _ m g h => exact t (patch kit fit m g h _)
  | raw _ h i v w f g => exact u (ending h i v w f g _ _)

theorem Image.reflect (kit : Kit r L P Q c) (fit : E C D)
    (a : Image r C L c x p) (b : Image r C L c y q)
    (e : Match (pad p i) (pad q j)) : Match x y := by
  obtain ⟨s,t,u⟩ := separation (r:=r) (C:=C) (P:=P) (Q:=Q) e
  cases a with
  | low l h =>
    obtain ⟨m,n⟩ := s (StarTypes.lowFacts h _ _ _ _)
    cases b with
    | low g r => exact StarTypes.lowCompare (StarWarm.more (Nat.le_succ _)) r l g e
    | coded _ v w z => exact (m (patch kit fit v w z _)).elim
    | raw _ v w k d f g => exact (n (ending v w k d f g _ _)).elim
  | coded l h k d =>
    obtain ⟨m,n⟩ := t (patch kit fit h k d _)
    cases b with
    | low _ r => exact (m (StarTypes.lowFacts r _ _ _ _)).elim
    | coded g v w z =>
      exact TrioNext.law.trans l.1 (TrioNext.law.trans
        (kit.compare (avoid kit h k d) (avoid kit v w z) z e) g.2)
    | raw _ v w a b f g => exact (n (ending v w a b f g _ _)).elim
  | raw l a b' k d f g =>
    obtain ⟨m,n⟩ := u (ending a b' k d f g _ _)
    cases b with
    | low _ r => exact (m (StarTypes.lowFacts r _ _ _ _)).elim
    | coded _ v w z => exact (n (patch kit fit v w z _)).elim
    | raw back _ _ v w _ _ => exact rawCompare v w l back e

#print axioms choose
#print axioms avoid
#print axioms Image.separate
#print axioms Image.reflect
end TreeThree.SevenTarget
end
