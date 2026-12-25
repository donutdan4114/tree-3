import TreeThree.AfterSpikeSpec
import TreeThree.AfterSpikeTree
import TreeThree.AfterSpikeLift

/-! For either one-arm pattern with a three-vertex child, record an
admissible terminal branch by its length. The target path has at
least three vertices even for a tip, so all terminals stay strict. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open RayShape (node bush up chain ray)
open StarWarm (graft)
open PairStart (aa ff Big)
open Inside (Safe)
open CombLevels (Word tree)
open AfterSpikeCode (Input Terminal)
variable {n : Nat} {T V C X Y : Tree 1}

private def line (X : Tree 1) : Word := ⟨X.n+1,[]⟩

private theorem lineSize (X : Tree 1) : (tree (line X)).n = X.n+2 := by
  simp [CombLevels.cost,CombLevels.weight,CombLevels.forks,line]
  omega

private theorem cherry : E (tree ⟨0,[0]⟩) (bush 2) := by
  apply (NativeBranches.exact ..).mp
  apply (NativeBranches.constructorLaw ..).mpr
  refine .inl ⟨rfl,id,fun _ _ e => e,fun i => ?_⟩
  change NativeBranches.Enters (NativeComb.arms true NativeComb.leaf i) _
  simp only [NativeComb.arms,ite_self]
  exact NativeComb.leafAt _

private theorem lineFree (X : Tree 1) :
    ¬ E (ff (n+1)) (graft (n+1) (tree (line X))) := by
  intro e
  have h := CombLevels.forkMono (ProfileTrees.law.trans cherry (StarWarm.reflect e))
  simp [CombLevels.forks,line] at h

private theorem lineBack (b : Bool)
    (a : ¬ E (ray (!b) 3) X) (c : ¬ E (ray (!b) 3) Y)
    (e : E (tree (line X)) (tree (line Y))) : E X Y := by
  have h := ProfileTrees.mono e
  rw [lineSize,lineSize] at h
  exact ProfileTrees.law.trans (InsideTerminal.simple b a) (ProfileTrees.law.trans
    (RayShape.mono b X.nonempty (by omega))
    (TrioNext.reverse (InsideTerminal.simple b c) (RayShape.size b Y.nonempty).symm))

private theorem pathTerminal (hn : 5 ≤ n) (b : Bool) :
    ∃ a : Terminal n (graft (n+1) (ray (!b) 3)),
    ∀ f, Input n (graft (n+1) (ray (!b) 3)) (node f) →
      ¬ E (ff (n+1)) (graft (n+1) (tree (a.word f))) := by
  classical
  have take (f : Fin (n+2) → Tree 1) :
      ∃ X, Input n (graft (n+1) (ray (!b) 3)) (node f) →
        E (node f) (graft (n+1) X) ∧ E (graft (n+1) X) (node f) ∧
        ¬ E (ray (!b) 3) X := by
    by_cases h : Input n (graft (n+1) (ray (!b) 3)) (node f)
    · obtain ⟨X,l,r⟩ := AfterSpikeCode.oneArm h.2.1
      exact ⟨X,fun _ => ⟨l,r,fun e =>
        h.2.2 (ProfileTrees.law.trans (MixedWarm.extend e) r)⟩⟩
    exact ⟨RayShape.tip,fun a => (h a).elim⟩
  choose a spec using take
  refine ⟨⟨fun f => line (a f),?_,?_⟩,fun f _ => lineFree (a f)⟩
  · intro f ok
    have r := (spec f ok).2.1
    have low : ¬ E (bush 7) (tree (line (a f))) := fun e =>
      StarWarm.combLow _ (ProfileTrees.law.trans (StarWarm.more (by decide)) e)
    have big : 3 ≤ (tree (line (a f))).n := by rw [lineSize]; have := (a f).nonempty; omega
    refine ⟨Inside.combSafe hn _,PairStart.graftBig (by omega) big low,?_⟩
    have h := ProfileTrees.mono r
    change (graft (n+1) (tree (line (a f)))).n ≤ 4*(node f).n
    rw [StarWarm.price] at h
    rw [StarWarm.price,lineSize]
    omega
  intro f g u v e
  obtain ⟨l,_,p⟩ := spec f u
  obtain ⟨_,r,q⟩ := spec g v
  have sub := lineBack b p q (StarWarm.reflect e)
  exact ProfileTrees.law.trans l (ProfileTrees.law.trans (MixedWarm.extend sub) r)

private theorem forkSafe (hn : 5 ≤ n) : Safe n (ff (n+1)) := by
  obtain ⟨_,z,_⟩ := PairStart.first (k:=n+1) (by omega)
  have size := (PairStart.small (n+1)).2.1
  obtain ⟨_,s,t,_⟩ := Inside.markerSizes n
  refine ⟨z.1.2,?_⟩
  rintro (e|e|e)
  · exact (by decide : (0:Fin 4) ≠ 3) (StrictSeeds.distinct hn e)
  · exact StarWarm.noSmall (by omega) e
  exact StarWarm.noSmall (by omega) e

/-- Retain the three-vertex fork as an absent marker, then use it to
separate the two groups at the root of a tree missing a unary extension. -/
theorem shortCases (hn : 5 ≤ n) {C : Tree 1}
    (e : C = aa (n+1) ∨ C = ff (n+1)) : Nonempty (Encoder n (up C)) := by
  have find : ∃ a : Terminal n C, ∀ f, Input n C (node f) →
      ¬ E (ff (n+1)) (graft (n+1) (tree (a.word f))) := by
    rcases e with rfl|rfl
    · exact pathTerminal hn false
    exact pathTerminal hn true
  obtain ⟨a,avoid⟩ := find
  obtain ⟨f,good,back⟩ := AfterSpikeCode.compileOmitting hn a (W:=bush 2) avoid
  have hit := (PairStart.first (k:=n+1) (by omega)).2.1.1.1
  obtain ⟨g,ok,reflect⟩ := AfterSpikeLift.lift (P:=C) (c:=4) (s:=0) (f:=f)
    hn (forkSafe hn) hit good back
  refine ⟨⟨g,?_,fun T V _ u _ v => reflect T V u v⟩⟩
  intro T _ u
  have bound := ok T u
  refine ⟨bound.safe,bound.big,bound.price.trans ?_⟩
  rw [(PairStart.small (n+1)).2.1,Nat.mul_zero]
  have h : n+4 ≤ (n+4)^2 := by nlinarith
  have p := T.nonempty
  nlinarith [Nat.sub_add_cancel p]

#print axioms shortCases
end TreeThree.AfterSpike
end
