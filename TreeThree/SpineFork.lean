import TreeThree.Surplus

/-! A fork with a green-to-blue guard arm and a body on its other arm.
Any comparison sends the body into the body arm, since the guard is unary
and the body has at least two children. -/
namespace TreeThree.Spine
open NativeBranches FundingShapes GoucherShape GoucherRuns GoucherSize GoucherReflect
open NativeComb (Mono)

def guardArm := unary C (leaf B)
def splitTree (a b : Nat) (X : Mono) := fork C (body a b X) guardArm

private def splitArms (a b : Nat) (X : Mono) (i : Fin 2) :=
  if i.val = 0 then body a b X else guardArm

theorem splitSize (a b : Nat) (X : Mono) :
    (splitTree a b X).nodes.length = 4+2*a+b+X.nodes.length := by
  rw [splitTree, fork, sizeGraft]
  have guard : guardArm.nodes.length = 2 := rfl
  simp [List.finRange, List.ofFn_succ, bodySize, guard]
  omega

variable {a b c d : Nat} {X Y : Mono}

theorem splitMark (pos : 0 < a+b) : FundingTail.hasB (real (splitTree a b X)) :=
  viaChild C (splitArms a b X) 0 (bodyMark pos)

private theorem fromBody {T : Bi} (e : Enters (splitTree a b X) T) :
    Enters (body a b X) T :=
  branch (k:=splitArms a b X) (t:=C) 0 e

theorem splitAvoidBody (pos : 0 < a+b) :
    ¬ Enters (splitTree a b X) (body c d Y) := by
  intro e
  rcases (constructorLaw C C (splitArms a b X) (kids c d Y)).mp e with
    ⟨_,f,_,hit⟩ | ⟨i,h⟩
  · exact noBodyDive pos (f 0) (hit 0)
  · exact noBodyDive pos i (fromBody h)

private theorem avoidGuard (pos : 0 < a+b) : ¬ Enters (body a b X) guardArm := by
  intro e
  obtain ⟨_,h⟩ := forcedDive C C (kids a b X) (fun _ : Fin 1 => leaf B) (by omega) e
  exact noLeaf (Nat.succ_pos _) h

theorem splitOrder (pos : 0 < a+b) (e : Enters (splitTree a b X) (splitTree c d Y)) :
    a ≤ c ∧ a+b ≤ c+d ∧ (a=c → b=d → Enters X Y) := by
  obtain ⟨i,h⟩ : ∃ i, Enters (body a b X) (splitArms c d Y i) := by
    rcases (constructorLaw C C (splitArms a b X) (splitArms c d Y)).mp e with
      ⟨_,f,_,hit⟩ | ⟨i,h⟩
    · exact ⟨f 0, hit 0⟩
    · exact ⟨i, fromBody h⟩
  unfold splitArms at h
  split at h
  · exact bodyOrder pos h
  · exact (avoidGuard pos h).elim

def splitSlot : Slot where
  build := splitTree
  extra := 4
  size := splitSize
  mark := splitMark
  order := splitOrder

#print axioms splitAvoidBody
#print axioms splitSlot
end TreeThree.Spine
