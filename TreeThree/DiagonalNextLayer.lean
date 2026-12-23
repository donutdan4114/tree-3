import TreeThree.DiagonalNextBox

/-! A finite row uses the even marker. Its diagonal uses the odd
marker. Neither uses the reserved marker R. -/
namespace TreeThree.DiagonalNext
open NativeBranches (real Enters)
open FundingShapes
open EJ (into)
open SafePair (data)
open DGoal (Safe)
open BoostNext (width)
open SafeGrowth (Low)
open Small (E)

def Avoid (t : Bi) (A : Small.Bi) := ¬ E (real t) A
def Reserved (A : Small.Bi) := Safe A ∧ Avoid R A
def Layer (i : Nat) (A : Small.Bi) := Reserved A ∧ Avoid (mark i) A
def Row (r h : Nat) (A : Small.Bi) := Layer (2*r+1) A ∧
  Avoid (spike (width h) (mark (2*r))) A
def Game (r : Nat) : Nat → Small.Bi → Prop
  | 0 => Layer (2*r)
  | h+1 => Row r (h+1)

variable {X Y A B : Small.Bi} {i h r m : Nat} {t u : Bi}

theorem avoid (ht : Avoid t A) (e : Enters t u) : Avoid u A := by
  rintro ⟨f⟩
  obtain ⟨g⟩ := (NativeBranches.exact ..).mp e
  exact ht ⟨f.comp g⟩

theorem inside (s : Safe A) (ht : Avoid t A) : ¬ Enters t (data A) := by
  intro e
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp e
  obtain ⟨g⟩ := (DModel.original s.1.1).2
  exact ht ⟨g.comp f⟩

theorem start : Layer 0 = Low := by
  funext A
  apply propext
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  exact avoid (t:=mark 0) h.2 (into (contains (by decide : 0 < 4) _) (contains (by decide : 0 < 4) _))

theorem grow (le : i ≤ h) (hx : Layer i X) : Layer h X := by
  induction h,le using Nat.le_induction with
  | base => exact hx
  | succ h _ ih => exact ⟨ih.1,avoid ih.2 (earlier h)⟩

theorem row (hx : Game r h X) : Row r h X := by
  cases h with
  | zero => exact ⟨grow (Nat.le_succ _) hx,avoid hx.2 (contains (Nat.succ_pos _) _)⟩
  | succ _ => exact hx

theorem beginGame (hx : Low X) (r h : Nat) : Game r h X := by
  rw [← start] at hx
  have hw := grow (Nat.zero_le (2*r)) hx
  cases h with
  | zero => exact hw
  | succ _ => exact ⟨grow (Nat.le_succ _) hw,avoid hw.2 (contains (Nat.succ_pos _) _)⟩

theorem later (hx : Game r h X) : Game r (h+1) X := by
  refine ⟨(row hx).1,avoid (row hx).2 ?_⟩
  have c : width h ≤ width (h+1) := by unfold width; omega
  exact (NativeBranches.constructorLaw ..).mpr (.inl ⟨rfl,Fin.castLE c,
    fun _ _ e => Fin.ext (congrArg (Fin.val (n:=width (h+1))) e),fun _ => EChain.self _⟩)

theorem keep (hx : Layer (i+1) X) (ha : Layer (i+1) A) :
    Layer (i+1) (box (mark i) m X A) := by
  refine ⟨⟨good (limited _) hx.1.1 ha.1.1,?_⟩,?_⟩
  · intro e
    exact noFork (by decide : 2 < 4) (noFrame (by decide) (noH i) (inside hx.1.1 hx.1.2) m)
      (inside ha.1.1 ha.1.2) ((NativeBranches.exact ..).mpr e)
  have no : ¬ Enters (spike 1 (mark i)) (mark i) := by
    intro e
    have := EChain.mono e
    rw [spikeSize,Nat.one_mul] at this
    omega
  intro e
  exact noFork (by decide : 2 < 3) (noFrame (by decide) no (inside hx.1.1 hx.2) m)
    (inside ha.1.1 ha.2) ((NativeBranches.exact ..).mpr e)

theorem keepGame (hx : Game r (h+1) X) (ha : Game r h A) :
    Game r (h+1) (box (mark (2*r)) (width h) X A) := by
  refine ⟨keep (row hx).1 (row ha).1,?_⟩
  intro e
  refine noFork (by unfold width; omega : 2 < width (h+1)) ?_
    (inside (row ha).1.1.1 (row (later ha)).2) ((NativeBranches.exact ..).mpr e)
  apply noSmall (by unfold width; omega)
  intro j
  rw [arms]
  split
  · exact inside (row hx).1.1.1 (row hx).2
  intro e
  have b := EChain.mono e
  rw [spikeSize] at b
  have := Nat.le_mul_of_pos_left (mark (2*r)).nodes.length (show 0 < width (h+1) by unfold width;omega)
  omega

theorem keepLayer (hx : Layer (2*(r+1)) X) (ha : Layer (2*r+1) A) :
    Layer (2*(r+1)) (box (mark (2*r+1)) 1 X A) := by
  rw [show 2*(r+1)=2*r+1+1 by omega] at hx ⊢
  exact keep hx (grow (Nat.le_succ _) ha)

end TreeThree.DiagonalNext
