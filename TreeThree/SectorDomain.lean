import TreeThree.SectorSplit

/-! Residual domains after the fourth, fifth, and sixth strict pairs. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open QuadPhase (Trio Match)
open MixOrder (Both)
open MiddleSingle (Large)
open PairStart (Big row)
open StrictSeeds (spike)
open Inside (m0)
variable {n : Nat} {A T V W U X Y : Tree 1} {x y : Trio}

def Ban (n : Nat) (A T : Tree 1) (x : Trio) := ¬ Match (row (n+1) A T) x

def Four (n : Nat) (A : Tree 1) (x : Trio) := OpenSlot n x ∧ Ban n (spike n) A x

def Five (n : Nat) (A : Tree 1) (x : Trio) := Four n A x ∧ Ban n (m0 n) A x

def Six (n : Nat) (A T : Tree 1) (x : Trio) := Five n A x ∧ Ban n (spike n) T x

def Markers (n : Nat) (A V : Tree 1) :=
  E (spike n) V ∨ E (m0 n) V ∨ E A V

def Larger (n : Nat) (A T V : Tree 1) := Markers n A V ∨ E T V

theorem growMarkers (m : Markers n A V) (e : E V W) : Markers n A W := by
  rcases m with a|a|a
  · exact .inl (ProfileTrees.law.trans a e)
  · exact .inr (.inl (ProfileTrees.law.trans a e))
  exact .inr (.inr (ProfileTrees.law.trans a e))

theorem growLarger (m : Larger n A T V) (e : E V W) : Larger n A T W :=
  m.elim (fun a => .inl (growMarkers a e)) (fun a => .inr (ProfileTrees.law.trans a e))

private theorem banDown (e : Match x y) {z : Trio} (m : ¬ Match z y) :
    ¬ Match z x := fun h => m (TrioNext.law.trans h e)

theorem downFour (m : Four n A y) (l : Large (n+1) x) (e : Match x y) : Four n A x :=
  ⟨⟨⟨⟨l,banDown e m.1.1.1.2⟩,banDown e m.1.1.2⟩,banDown e m.1.2⟩,banDown e m.2⟩

theorem downFive (m : Five n A y) (l : Large (n+1) x) (e : Match x y) : Five n A x :=
  ⟨downFour m.1 l e,banDown e m.2⟩

theorem downSix (m : Six n A T y) (l : Large (n+1) x) (e : Match x y) : Six n A T x :=
  ⟨downFive m.1 l e,banDown e m.2⟩

private theorem banOutside (hn : 5 ≤ n) (u : Big (n+1) U) (v : Big (n+1) V)
    (ps : ¬ E X U) (pa : ¬ E Y U) : Ban n X Y (row (n+1) U V) := by
  intro e
  exact (PairStart.compare (by omega) u v e).elim (fun z => ps z.1) (fun z => pa z.2)

private theorem banOther (g : Both x (row (n+1) U V)) (hit : E (spike n) U)
    (ban : Ban n (spike n) Y x) : ¬ E Y V := fun h =>
  ban (TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) hit h) g.2)

theorem sectorFour (hn : 5 ≤ n) : Sector n (Four n A) (Markers n A) := by
  refine ⟨hn,fun m => m.1.1,growMarkers,.inl (ProfileTrees.law.refl _),?_,?_⟩
  · intro U V u v no
    have free : Free n U := ⟨fun h => no (.inl h),fun h => no (.inr (.inl h))⟩
    exact ⟨(openSlot hn).mpr ⟨V,U,Inside.swap ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,
      v,u,free⟩,banOutside hn u v free.1 (fun h => no (.inr (.inr h)))⟩
  intro x U V m g _ _ hit a
  rcases a with a|a|a
  · exact banOther g hit m.1.1.1.2 a
  · exact banOther g hit m.1.1.2 a
  exact banOther g hit m.2 a

theorem sectorFive (hn : 5 ≤ n) : Sector n (Five n A) (Markers n A) := by
  have b := sectorFour (A:=A) hn
  refine ⟨hn,fun m => b.base m.1,b.grow,b.spike,?_,fun m => b.other m.1⟩
  intro U V u v no
  exact ⟨b.free u v no,banOutside hn u v (fun h => no (.inr (.inl h)))
    (fun h => no (.inr (.inr h)))⟩

theorem sectorSix (hn : 5 ≤ n) : Sector n (Six n A T) (Larger n A T) := by
  have b := sectorFive (A:=A) hn
  refine ⟨hn,fun m => b.base m.1,growLarger,.inl b.spike,?_,?_⟩
  · intro U V u v no
    exact ⟨b.free u v (fun h => no (.inl h)),banOutside hn u v (fun h => no (.inl (.inl h)))
      (fun h => no (.inr h))⟩
  intro x U V m g u v hit a
  exact a.elim (b.other m.1 g u v hit) (banOther g hit m.2)

#print axioms growMarkers
#print axioms growLarger
#print axioms downFour
#print axioms downFive
#print axioms downSix
#print axioms sectorFour
#print axioms sectorFive
#print axioms sectorSix
end TreeThree.AfterSpike
end
