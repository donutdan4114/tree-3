import TreeThree.QuadPhaseTriple

/-! The pure tree underlying each quadruple can be read in order.
In particular, any compulsory first shape of the one-colour game
at allowance four gives a compulsory shape for turn twelve. -/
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

open MultiOrder (Only)
open GoucherRuns (weak)
variable {ys : List Small.Bi}

def OptimalGreen (xs : List Small.Bi) :=
  TreeLegal 4 xs ∧ (∀ T ∈ xs, Only 1 T) ∧ xs.length = weak 3

def Link (w : Bi) (U T : Small.Bi) :=
  ∃ X, ¬ Has X ∧ SameTree (rack w X) U ∧ SameTree X T

theorem Link.lift (h : Link w U T) (e : SameTree X T) : SameTree (rack w X) U := by
  obtain ⟨Y,_,u,v⟩ := h
  have lift {A D : Bi} (c : E (real A) (real D)) :
      E (real (rack w A)) (real (rack w D)) :=
    (NativeBranches.exact ..).mp (rackMono w ((NativeBranches.exact ..).mpr c))
  exact ⟨ProfileTrees.law.trans (lift (ProfileTrees.law.trans e.1 v.2)) u.1,
    ProfileTrees.law.trans u.2 (lift (ProfileTrees.law.trans v.1 e.2))⟩

theorem corresponding (h : List.Forall₂ (Link w) xs ys) (m : T ∈ ys) :
    ∃ U ∈ xs, Link w U T := by
  induction h with
  | nil => contradiction
  | cons r _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,.head _,r⟩
    obtain ⟨U,k,g⟩ := ih m
    exact ⟨U,.tail _ k,g⟩

theorem unpackOrdered (s : Payload w) (ok : TreeLegal (t+8) xs) (all : ∀ T ∈ xs, Free w T) :
    ∃ ys, TreeLegal t ys ∧ (∀ U ∈ ys, Only 1 U) ∧ ys.length = xs.length ∧
      List.Forall₂ (Link w) xs ys := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,by simp,rfl,.nil⟩
  | cons U xs ih =>
    obtain ⟨X,c,e⟩ := Eleven.singleQuad s (all U (.head _)).1 (all U (.head _)).2
    obtain ⟨ys,leg,p,len,links⟩ := ih ok.2.2 (fun V m => all V (.tail _ m))
    have id := (NativeBranches.exact ..).mp (EChain.self X)
    refine ⟨real X::ys,⟨?_,?_,leg⟩,List.forall_mem_cons.mpr ⟨plainOnly c,p⟩,
      by simp only [List.length_cons,len],.cons ⟨X,c,e,id,id⟩ links⟩
    · have le : (rack w X).nodes.length ≤ t+8 := e.size.le.trans ok.1
      rw [rackSize s] at le
      change X.nodes.length ≤ t
      omega
    intro T m cmp
    obtain ⟨V,k,Y,_,u,v⟩ := corresponding links m
    have d := (NativeBranches.exact ..).mpr (ProfileTrees.law.trans cmp v.2)
    have hit := (NativeBranches.exact ..).mp (rackMono w d)
    exact ok.2.1 V k (ProfileTrees.law.trans e.2 (ProfileTrees.law.trans hit u.1))

theorem optimal (s : Payload w) (best : Phase.Best 12 (Free w) xs) :
    ∃ ys, OptimalGreen ys ∧ List.Forall₂ (Link w) xs ys := by
  obtain ⟨ys,leg,p,len,h⟩ := unpackOrdered (t:=4) s best.1 best.2.1
  exact ⟨ys,⟨leg,p,len.trans (best.2.2.trans (twelve s))⟩,h⟩

theorem first (s : Payload w) (best : Phase.Best 12 (Free w) (U::xs)) :
    ∃ T ys, OptimalGreen (T::ys) ∧ Link w U T ∧ List.Forall₂ (Link w) xs ys := by
  obtain ⟨_,good,h⟩ := optimal s best
  cases h with
  | cons a b => exact ⟨_,_,good,a,b⟩

theorem forced (s : Payload w) (best : Phase.Best 12 (Free w) (U::xs))
    (must : ∀ {T ys}, OptimalGreen (T::ys) → SameTree X T) : SameTree (rack w X) U := by
  obtain ⟨_,_,good,h,_⟩ := first s best
  exact h.lift (must good)

#print axioms optimal
#print axioms forced
end TreeThree.QuadPhase
