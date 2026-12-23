import TreeThree.FanGuard

/-! The split protector now has two blue leaves. The first six trees
remain unchanged. At turns 8, 9, 10 and 15 or later the four blocks
start with weak inputs 0, 0, 2 and 8 respectively. -/
namespace TreeThree.HighFan
open NativeBranches FundingShapes GoucherRuns GoucherShape GoucherSize GoucherReflect
open NativeComb (Mono)
open Guard (refl trans)
open FanGuard (fan arm)
open Spine (firstSix sixMem)

def splitTree (a b : Nat) (X : Mono) := fork C (body a b X) (fan 1)
def splitArms (a b : Nat) (X : Mono) (i : Fin 2) :=
  if i.val=0 then body a b X else fan 1

variable {a b c d : Nat} {X Y : Mono} {T : Bi}

theorem splitSize (a b : Nat) (X : Mono) :
    (splitTree a b X).nodes.length = 5+2*a+b+X.nodes.length := by
  rw [splitTree,fork,sizeGraft]
  have guard : (fan 1).nodes.length = 3 := rfl
  simp [List.finRange,List.ofFn_succ,bodySize,guard]
  omega

theorem fromBody (e : Enters (splitTree a b X) T) : Enters (body a b X) T :=
  branch (k:=splitArms a b X) (t:=C) 0 e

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
  · exact (FanGuard.noBody pos 1 0 h).elim

def slot : Slot where
  build := splitTree
  extra := 5
  size := splitSize
  mark := fun {a b X} pos => viaChild C (splitArms a b X) 0 (bodyMark pos)
  order := splitOrder

theorem rootBlue (h : T ∈ firstSix) :
    ∃ p, ∃ F : Fin p → Bi, T = graft B F ∧ 0 < p := by
  simp [firstSix,pre] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,_,rfl,by decide⟩
  · exact ⟨2,_,rfl,by decide⟩
  all_goals exact ⟨1,_,rfl,by decide⟩

theorem avoidSixSplit (h : T ∈ firstSix) : ¬ Enters T (splitTree a b X) := by
  obtain ⟨p,k,rfl,pos⟩ := rootBlue h
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩ | ⟨i,dive⟩
  · contradiction
  change Enters _ (if i.val=0 then body a b X else fan 1) at dive
  split at dive
  · exact GoucherPre.avoidBody (sixMem h) dive
  exact (FanGuard.Tip.guarded 1 0 (by decide : 1<2)).noBlue pos dive

theorem old : Enters (Spine.splitTree a b X) (splitTree a b X) := by
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,id,fun _ _ e => e,?_⟩
  intro i
  change Enters (if i.val=0 then body a b X else Spine.guardArm)
    (if i.val=0 then body a b X else fan 1)
  split
  · exact refl _
  exact (constructorLaw ..).mpr (.inl ⟨rfl,fun _ => 0,fun i j _ => Subsingleton.elim i j,
    fun _ => refl _⟩)

open TreeResearch GlobalExchange

theorem opening : ∃ xs, TreeLegal 8 xs ∧ 7+weak 8 ≤ xs.length ∧
    ∀ T∈xs, ∃ a b, 0 < a+b ∧ Has slot a b T := by
  have hz : slot.extra=5 := rfl
  have one := weakGrow 0
  have boost := Spine.five
  obtain ⟨us,uok,ul,uf⟩ := block slot 1 0 8 0 (by decide) (by omega)
  obtain ⟨vs,vok,vl,vf⟩ := block slot 0 3 (8+us.length) 0 (by decide) (by omega)
  obtain ⟨ws,wok,wl,wf⟩ := block slot 0 2 (8+us.length+vs.length) 2 (by decide) (by omega)
  obtain ⟨xs,xok,xl,xf⟩ := block slot 0 1 (8+us.length+vs.length+ws.length) 8
    (by decide) (by omega)
  have tail := DecimalExchange.join wok xok (by
    intro T ht U hu e
    have := booked (by decide) (wf T ht) (xf U hu) e
    omega)
  have short : ∀ T∈ws++xs, ∃ b, 0 < b ∧ b ≤ 2 ∧ Has slot 0 b T := by
    intro T ht
    rcases List.mem_append.mp ht with hw|hx
    · exact ⟨2,by decide,by decide,wf _ hw⟩
    · exact ⟨1,by decide,by decide,xf _ hx⟩
  have middle := DecimalExchange.join vok tail (by
    intro T ht U hu e
    obtain ⟨b,_,le,hb⟩ := short U hu
    have := booked (by decide) (vf T ht) hb e
    omega)
  have full := DecimalExchange.join uok middle (by
    intro T ht U hu e
    rcases List.mem_append.mp hu with hv|hs
    · have := booked (by decide) (uf T ht) (vf U hv) e
      omega
    · obtain ⟨b,_,_,hb⟩ := short U hs
      have := booked (by decide) (uf T ht) hb e
      omega)
  refine ⟨_,full,by simp only [List.length_append]; omega,?_⟩
  intro T ht
  rcases List.mem_append.mp ht with hu|h
  · exact ⟨1,0,by decide,uf _ hu⟩
  rcases List.mem_append.mp h with hv|hs
  · exact ⟨0,3,by decide,vf _ hv⟩
  obtain ⟨b,pos,_,hb⟩ := short T hs
  exact ⟨0,b,by omega,hb⟩

#print axioms splitOrder
#print axioms opening
end TreeThree.HighFan
