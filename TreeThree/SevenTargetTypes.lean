import TreeThree.SevenKit

/-! Three classes of replay images. The low case has two upper arms.
Among high outputs the common code avoids every upper marker and
the raw middle pair avoids C. These tests survive unary padding. -/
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

def Good (k : Nat) (C P Q : Tree 1) (x : Trio) :=
  High (bush (k+1)) x ∧ (Two (bush (k+2)) x ∨ ∃ i j, i ≠ j ∧
    (E (bush (k+3)) (x i) ∨ E P (x i) ∨ E Q (x i)) ∧ E C (x j))

def Patch (r : Nat) (C P Q : Tree 1) (x : Trio) :=
  High (bush (r+1)) x ∧ ¬ Two (bush (r+2)) x ∧
    (¬ One (bush (r+3)) x ∧ ¬ One P x ∧ ¬ One Q x) ∧ Two C x

def End (r : Nat) (C : Tree 1) (x : Trio) :=
  High (bush (r+1)) x ∧ ¬ Two (bush (r+2)) x ∧ One (bush (r+3)) x ∧ ¬ Two C x ∧
    ¬ ∃ i j, i ≠ j ∧ E (bush (r+2)) (x i) ∧ E C (x j)

def Start (r : Nat) (x : Trio) := ¬ High (bush (r+1)) x ∧ Two (bush (r+2)) x

theorem separation (e : Match x y) :
    (Start r x → ¬ Patch r C P Q y ∧ ¬ End r C y) ∧
    (Patch r C P Q x → ¬ Start r y ∧ ¬ End r C y) ∧
    (End r C x → ¬ Start r y ∧ ¬ Patch r C P Q y) :=
  ⟨fun s => ⟨fun p => p.2.1 (s.2.map e), fun q => q.2.1 (s.2.map e)⟩,
   fun p => ⟨fun s => s.1 (p.1.map e), fun q => q.2.2.2.1 (p.2.2.2.map e)⟩,
   fun q => ⟨fun s => s.1 (q.1.map e), fun p => p.2.2.1.1 (q.2.2.1.map e)⟩⟩

theorem patch (kit : Kit r L P Q c) (fit : E C D)
    (miss : ¬ E L W) (u : ¬ E B U) (v : ¬ E B V) (j) :
    Patch r C P Q (pad (row c ![W,U,V]) j) := by
  let X := ![W,U,V]
  have safe : ∀ i, ¬ E L (X i) := by
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact miss
    · exact kit.middle u
    exact kit.middle v
  have absent (i : Fin 3) := kit.omit (safe i)
    (show SevenKit.Ok r (X i) (tick i j) from fun hit =>
      if_neg (show i ≠ 2 from fun eq => v (show E B (X 2) from eq ▸ hit)))
  change Patch r C P Q (pad (row c X) j)
  have unique (i : Fin 3) (e : E B (pad (row c X) j i)) : i=0 := by
    rw [atIndex] at e
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · rfl
    · exact ((kit.mid _ _ u).2 e).elim
    exact ((kit.mid _ _ v).2 e).elim
  refine ⟨?_,?_,⟨?_,?_,?_⟩,1,2,by decide,?_,?_⟩
  · intro i
    rw [atIndex]
    exact kit.large (safe i) _
  · rintro ⟨i,k,ne,a,b⟩
    exact ne ((unique _ a).trans (unique _ b).symm)
  · rintro ⟨i,a⟩
    rw [atIndex] at a
    exact (absent i).1 a
  · rintro ⟨i,a⟩
    rw [atIndex] at a
    exact (absent i).2.1 a
  · rintro ⟨i,a⟩
    rw [atIndex] at a
    exact (absent i).2.2 a
  · exact ProfileTrees.law.trans fit (kit.mid U 0 u).1
  exact ProfileTrees.law.trans fit (ProfileTrees.law.trans (kit.mid V 0 v).1 (stemIn _ j))

theorem ending (a : E A U) (b : E A V)
    (u : ¬ E B U) (v : ¬ E B V) (cu : ¬ E C U) (cv : ¬ E C V) (W j) :
    End r C (pad ![U,V,fork Z W] j) := by
  let X := pad ![U,V,fork Z W] j
  have only (T : Tree 1) (l : ¬ E T U) (q : ¬ E T V) (i : Fin 3)
      (s : E T (X i)) : i=2 := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact (l s).elim
    · exact (q s).elim
    rfl
  have unique (T : Tree 1) (l : ¬ E T U) (n : ¬ E T V) : ¬ Two T X := by
    rintro ⟨i,k,ne,y,z⟩
    exact ne ((only T l n i y).trans (only T l n k z).symm)
  have z : E Z (X 2) := ProfileTrees.law.trans (GuardPair.left _ _) (stemIn _ j)
  refine ⟨?_,unique _ u v,⟨2,z⟩,unique _ cu cv,?_⟩
  · intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact a
    · exact b
    exact ProfileTrees.law.trans (StarWarm.more (by omega : r+1 ≤ r+3)) z
  rintro ⟨i,k,n,h,g⟩
  exact n ((only _ u v _ h).trans (only _ cu cv _ g).symm)

theorem safe (e : Match x y) (s : Good r C P Q x) (u : E B P) (v : E B Q) :
    ¬ Start r y ∧ ¬ Patch r C P Q y ∧ ¬ End r C y := by
  refine ⟨fun f => f.1 (s.1.map e),?_,?_⟩
  · intro f
    rcases s.2 with t|⟨i,_,_,h,_⟩
    · exact f.2.1 (t.map e)
    rcases h with a|a|a
    · exact f.2.2.1.1 ((show One Z x from ⟨i,a⟩).map e)
    · exact f.2.2.1.2.1 ((show One P x from ⟨i,a⟩).map e)
    exact f.2.2.1.2.2 ((show One Q x from ⟨i,a⟩).map e)
  intro f
  rcases s.2 with t|⟨i,j,n,h,g⟩
  · exact f.2.1 (t.map e)
  obtain ⟨p,inj,hp⟩ := e
  apply f.2.2.2.2
  refine ⟨_,_,inj.ne n,?_,ProfileTrees.law.trans g (hp _)⟩
  apply ProfileTrees.law.trans _ (hp _)
  rcases h with z|z|z
  · exact ProfileTrees.law.trans (StarWarm.more (by omega : r+2 ≤ r+3)) z
  · exact ProfileTrees.law.trans u z
  exact ProfileTrees.law.trans v z

#print axioms separation
#print axioms patch
#print axioms ending
#print axioms safe
end TreeThree.SevenTarget
end
