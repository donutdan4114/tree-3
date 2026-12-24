import TreeThree.ElevenBase
import TreeThree.ElevenQuadBound

/-! Put the four green sides in nonincreasing order by size. If the
first frame misses the two-edge shape, there is a single forbidden
three-vertex tree common to all subsequent sides. -/
namespace TreeThree.Eleven
open TreeResearch NativeBranches FundingShapes EJ
open T5 (arms frame forkTop)
open DPrelude (green)
open MixedOrder (Fits frameEnter)
open Small (E)
open Shift (Payload)
open MarkedNext (SameTree)

structure Table where
  side : Fin 4 → Bi
  clear : ∀ i, ¬ Has (side i)
  desc : ∀ ⦃i j⦄, i ≤ j → (side j).nodes.length ≤ (side i).nodes.length

namespace Table
variable {w U V X : Bi} {T S : Small.Bi}

def raw (w : Bi) (c : Table) := frame (unary B w) c.side

theorem represent (h : Quad w T) : ∃ c, SameTree (raw w c) T := by
  obtain ⟨us,g,eq⟩ := h
  let key (i : Fin 4) : OrderDual Nat := (us i).nodes.length
  let σ := Tuple.sort key
  let c : Table := ⟨us ∘ σ,fun i => g _,fun {_ _} h => Tuple.monotone_sort key h⟩
  have a : Fits c.side us := ⟨σ,σ.injective,fun _ => EChain.self _⟩
  have b : Fits us c.side := by
    refine ⟨σ.symm,σ.symm.injective,?_⟩
    intro i
    change Enters (us i) (us (σ (σ.symm i)))
    rw [σ.apply_symm_apply]
    exact EChain.self _
  exact ⟨c,ProfileTrees.law.trans ((NativeBranches.exact ..).mp (frameEnter a _)) eq.1,
    ProfileTrees.law.trans eq.2 ((NativeBranches.exact ..).mp (frameEnter b _))⟩

def extra (c : Table) (i : Fin 4) := (c.side i).nodes.length - 1

def part (c : Table) : Partition :=
  ⟨c.extra 0,c.extra 1,c.extra 2,c.extra 3,
    Nat.sub_le_sub_right (c.desc (by decide : (2 : Fin 4) ≤ 3)) _,
    Nat.sub_le_sub_right (c.desc (by decide : (1 : Fin 4) ≤ 2)) _,
    Nat.sub_le_sub_right (c.desc (by decide : (0 : Fin 4) ≤ 1)) _⟩

theorem size (s : Payload w) (c : Table) : (raw w c).nodes.length = 9 + c.part.mass := by
  rw [raw,T5.frameSize s.size]
  have list : List.finRange 4 = [0,1,2,3] := by decide
  simp only [list,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,part,Partition.mass,extra]
  have a := NineCover.pos (c.side 0)
  have b := NineCover.pos (c.side 1)
  have d := NineCover.pos (c.side 2)
  have e := NineCover.pos (c.side 3)
  omega

theorem shortSide (h : ¬ Has X) (le : X.nodes.length ≤ 2) : Enters X (green 2) := by
  have a : NineQuad.Straight X := fun cmp =>
    absurd ((show 3 ≤ X.nodes.length from EChain.mono cmp).trans le) (by decide)
  exact a.order (Tenth.Four.line 2) h (EChain.blue_not_stem _ _)
    (le.trans (by decide : 2 ≤ 3))

def single (w U : Bi) := frame (unary B w) (Tenth.one U 3)

theorem exclusion (s : Payload w) (c : Table) (eq : SameTree (raw w c) T)
    (fit : T.n ≤ 11) (miss : ¬ SameTree (Target w) T) :
    ∃ U, Payload U ∧ E T (real (single w U)) := by
  have top : ¬ 2 ≤ (c.side 1).nodes.length := by
    intro large
    have h : Fits NineQuad.edges c.side := by
      refine ⟨id,Function.injective_id,?_⟩
      intro i
      rcases (by decide : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3) i with rfl|rfl|rfl|rfl
      · exact NineCover.greenEdge (c.clear 0) (large.trans (c.desc (by decide)))
      · exact NineCover.greenEdge (c.clear 1) large
      · exact DModel.green (c.clear 2)
      exact DModel.green (c.clear 3)
    have e : E (real (Target w)) T :=
      ProfileTrees.law.trans ((NativeBranches.exact ..).mp (frameEnter h _)) eq.1
    have sz : (real (Target w)).n = 11 := by
      change (Target w).nodes.length = _
      rw [Target,T5.frameSize s.size]
      rfl
    exact miss ⟨e,DUnique.reverse e (Nat.le_antisymm (ProfileTrees.mono e) (fit.trans sz.ge))⟩
  by_cases large : 3 ≤ (c.side 0).nodes.length
  · obtain ⟨U,p,h⟩ : ∃ U, Payload U ∧ Enters U (c.side 0) := by
      rcases NineCover.greenThree (c.clear 0) large with m|m
      · exact ⟨_,.inl rfl,m⟩
      exact ⟨_,.inr rfl,m⟩
    have e : E (real (single w U)) T := ProfileTrees.law.trans
      ((NativeBranches.exact ..).mp (frameEnter (Tenth.place c.clear le_rfl 0 h) _)) eq.1
    have sz : (real (single w U)).n = 11 := by
      change (Tenth.tree w (Tenth.one U 3)).nodes.length = _
      rw [Tenth.oneSize s]
      rcases p with rfl|rfl <;> rfl
    exact ⟨U,p,DUnique.reverse e (Nat.le_antisymm (ProfileTrees.mono e) (fit.trans sz.ge))⟩
  refine ⟨green 2,.inl rfl,ProfileTrees.law.trans eq.2 ((NativeBranches.exact ..).mp ?_)⟩
  apply frameEnter
  refine ⟨id,Function.injective_id,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => exact shortSide (c.clear 0) (by omega)
  | succ j =>
    have a := c.desc (show (1 : Fin 4) ≤ j.succ from Nat.succ_le_succ (Nat.zero_le j.val))
    have b := NineCover.pos (c.side j.succ)
    exact SevenArms.rev (DModel.green (c.clear j.succ)) (by change 1 = _; omega)

def Avoid (U : Bi) (c : Table) := ∀ i, ¬ Enters U (c.side i)

theorem omitted {c : Table} (eq : SameTree (raw w c) S)
    (ban : ¬ E (real (single w U)) S) : Avoid U c :=
  fun i h => ban (ProfileTrees.law.trans ((NativeBranches.exact ..).mp
    (frameEnter (Tenth.place c.clear le_rfl i h) _)) eq.1)

private theorem absent {p : Small.Bi} (c : ¬ Has X) (no : ¬ Enters U X)
    (eq : E (real (unary B U)) p) : ¬ E p (real (unary B X)) := by
  intro e
  have sub := (NativeBranches.exact ..).mpr (ProfileTrees.law.trans eq e)
  rcases (constructorLaw ..).mp sub with ⟨_,_,_,hit⟩|⟨i,d⟩
  · exact no (hit 0)
  exact c (into (hasRoot _) d)

theorem compare (u : Payload U) {c d : Table} (a : Avoid U c) (b : Avoid U d)
    (le : Partition.below c.part d.part) (w : Bi) : Enters (raw w c) (raw w d) := by
  have sizes (i) : (c.side i).nodes.length ≤ (d.side i).nodes.length := by
    have h : c.extra i ≤ d.extra i := by
      rcases (by decide : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3) i with rfl|rfl|rfl|rfl
      · exact le.1
      · exact le.2.1
      · exact le.2.2.1
      exact le.2.2.2
    unfold extra at h
    have := NineCover.pos (d.side i)
    omega
  apply frameEnter
  refine ⟨id,Function.injective_id,?_⟩
  intro i
  rcases u with rfl|rfl
  · exact PayloadOrder.reflect (.inr rfl) (c.clear _) (d.clear _)
      (absent (c.clear _) (a i) T5.stars.avoid)
      (absent (d.clear _) (b i) T5.stars.avoid) (sizes i)
  exact PayloadOrder.reflect (.inl rfl) (c.clear _) (d.clear _)
    (absent (c.clear _) (a i) T5.chain.avoid)
    (absent (d.clear _) (b i) T5.chain.avoid) (sizes i)

#print axioms represent
#print axioms exclusion
#print axioms compare
end Table
end TreeThree.Eleven
