import TreeThree.QuadPhase
import TreeThree.WidthBoostFrames

/-! The whole quadruple phase after the two-edge move has exactly
the unrestricted one-colour maximum. Its allowance is reduced by
eight vertices for the tag, root and three prescribed leaves. -/
namespace TreeThree.QuadPhase
open TreeResearch NativeBranches FundingShapes EJ
open MarkedNext (SameTree)
open T5 (frame arms pair high)
open MixedOrder (Fits frameEnter frameMatch)
open Eleven (Quad Triple Target)
open Shift (Payload)
open Small (E)

variable {w X Y Z A D : Bi} {T U V : Small.Bi} {a b c : Fin 3 → Bi}
  {t k n : Nat} {xs : List Small.Bi}

open GlobalExchange (peak peakSpec Inside)
open MultiOrder (Only)
open NativeAddresses (present isomorphism)
open GoucherRuns (weak)

def Free (w : Bi) (T : Small.Bi) := Quad w T ∧ ¬ E (real (Target w)) T

theorem plainOnly (c : ¬ Has X) : Only 1 (real X) := by
  by_contra no
  obtain ⟨i,h⟩ := OpeningMark.zeroExists no
  apply c
  apply (NativeBranches.exact ..).mpr
  refine ⟨⟨fun _ => i,fun {_ _} _ => Subsingleton.elim (α:=Fin 1) _ _,?_,?_⟩⟩
  · intro j
    rw [Subsingleton.elim (α:=Fin 1) j 0]
    exact h
  intro _ _
  exact ((real X).idem _).symm

theorem rackValid (s : Payload w) (c : ¬ Has X) : Free w (real (rack w X)) := by
  have clear : ∀ i, ¬ Has (arms X (Greens.gs 3) i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact c
    | succ j => exact Eight.green
  have id := (NativeBranches.exact ..).mp (EChain.self (rack w X))
  refine ⟨⟨_,clear,id,id⟩,?_⟩
  intro e
  obtain ⟨f,inj,sub⟩ := frameMatch (xs:=NineQuad.edges) s.size (EightGreen.noTag clear)
    ((NativeBranches.exact ..).mpr e)
  have force (i : Fin 4) (size : (NineQuad.edges i).nodes.length = 2) : f i = 0 := by
    have h := sub i
    cases k : f i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [k] at h
      have le : (NineQuad.edges i).nodes.length ≤ 1 := EChain.mono h
      omega
  exact absurd (inj ((force 0 rfl).trans (force 1 rfl).symm)) (by decide)

theorem unpackQuad (s : Payload w) (ok : TreeLegal (t+8) xs) (all : ∀ T ∈ xs, Free w T) :
    ∃ ys, TreeLegal t ys ∧ (∀ U ∈ ys, Only 1 U) ∧ ys.length = xs.length ∧
      ∀ U ∈ ys, ∃ T ∈ xs, ∃ X, U = real X ∧ SameTree (rack w X) T := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,by simp⟩
  | cons T xs ih =>
    obtain ⟨X,c,e⟩ := Eleven.singleQuad s (all T (.head _)).1 (all T (.head _)).2
    obtain ⟨ys,leg,p,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    refine ⟨real X::ys,⟨?_,?_,leg⟩,List.forall_mem_cons.mpr ⟨plainOnly c,p⟩,
      by simp only [List.length_cons,len],?_⟩
    · have le : (rack w X).nodes.length ≤ t+8 := e.size.le.trans ok.1
      rw [rackSize s] at le
      change X.nodes.length ≤ t
      omega
    · intro U m cmp
      obtain ⟨V,k,Y,rfl,d⟩ := each U m
      have hit := (NativeBranches.exact ..).mp (rackMono w ((NativeBranches.exact ..).mpr cmp))
      exact ok.2.1 V k (ProfileTrees.law.trans e.2 (ProfileTrees.law.trans hit d.1))
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨T,.head _,X,rfl,e⟩
    obtain ⟨V,k,Y,u,d⟩ := each U m
    exact ⟨V,.tail _ k,Y,u,d⟩

noncomputable def wrap (w : Bi) (T : Small.Bi) := real (rack w (present T))

theorem packQuad (s : Payload w) (ok : TreeLegal t xs) (all : ∀ U ∈ xs, Only 1 U) :
    TreeLegal (t+8) (xs.map (wrap w)) ∧ ∀ T ∈ xs.map (wrap w), Free w T := by
  refine ⟨?_,?_⟩
  · induction xs generalizing t with
    | nil => trivial
    | cons T xs ih =>
      refine ⟨?_,?_,ih ok.2.2 (fun U m => all U (.tail _ m))⟩
      · change (rack w (present T)).nodes.length ≤ _
        rw [rackSize s,NativeAddresses.size]
        have := ok.1
        omega
      intro V m e
      obtain ⟨U,k,rfl⟩ := List.mem_map.mp m
      have c := Eight.Multi.greenClean (WidePure.only (all U (.tail _ k)))
      have hit := WidthBoost.frameOrder (k:=3) (U:=present T) s Eight.green c
        ((NativeBranches.exact ..).mpr e)
      obtain ⟨f,_,_⟩ := isomorphism T
      obtain ⟨_,g,_⟩ := isomorphism U
      obtain ⟨u⟩ := (NativeBranches.exact ..).mp hit
      exact ok.2.1 _ k ⟨g.comp (u.comp f)⟩
  intro V m
  obtain ⟨U,k,rfl⟩ := List.mem_map.mp m
  exact rackValid s (WidePure.only (all U k))

theorem reducedQuad (s : Payload w) (t : Nat) :
    peak (t+8) (Free w) = peak t (fun _ : TreeResearch.Tree 1 => True) := by
  rw [←MultiOrder.purePeak (1 : Fin 2)]
  let P := Inside (fun _ : TreeResearch.Tree 2 => True) (Only 1)
  apply Nat.le_antisymm
  · obtain ⟨xs,ok,all,len⟩ := (peakSpec (t+8) (Free w)).1
    obtain ⟨ys,leg,p,k,_⟩ := unpackQuad s ok all
    rw [←len,←k]
    exact (peakSpec t P).2 ys leg (fun U m => ⟨trivial,p U m⟩)
  obtain ⟨ys,leg,p,len⟩ := (peakSpec t P).1
  obtain ⟨ok,all⟩ := packQuad s leg (fun U m => (p U m).2)
  have := (peakSpec (t+8) (Free w)).2 _ ok all
  rw [List.length_map,len] at this
  exact this

theorem lengthQuad (s : Payload w) (t : Nat) : peak (t+9) (Free w) = weak t :=
  reducedQuad s (t+1)

theorem twelve (s : Payload w) : peak 12 (Free w) = weak 3 := lengthQuad s 3

#print axioms reducedQuad
#print axioms twelve
end TreeThree.QuadPhase
