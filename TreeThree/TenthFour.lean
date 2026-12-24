import TreeThree.TenthFourBase

/-! Starting with five leaves permits a three-move prefix. Its
second tree has a branching side and its third has two nonleaf
sides, so none of these moves enters the width-four code. -/
namespace TreeThree.Tenth
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (peak peakSpec)
open Small (E)
open Shift (Payload)
open T5 (arms frame forkTop)
open DPrelude (green)
open Greens (gs)
open MixedOrder (frameMatch)
open NineQuad (tripleClear edges edgesClear Straight)
open MarkedNext (Wide wideValid)

variable {p Y T : Small.Bi} {w U : Bi} {n : Nat} {xs : Fin n → Bi}

namespace Four

def branch := arms forkTop (gs 3)
def middle (w : Bi) := frame (unary B w) branch

def pre (w : Bi) :=
  [frame (unary B w) (gs 5),middle w,frame (unary B w) edges]

theorem branchClear (i) : ¬ Has (branch i) := by
  cases i using Fin.cases with
  | zero => exact Shift.Payload.clear (w:=forkTop) (.inr rfl)
  | succ => exact Eight.green

theorem line (k : Nat) : Straight (green k) := by
  induction k with
  | zero => exact fun e => absurd (EChain.mono e) (by decide : ¬ 3 ≤ 1)
  | succ k ih => exact ih.up

theorem middleOut (s : Payload w) (c : ∀ i, ¬Has (xs i)) (straight : ∀ i, Straight (xs i)) :
    ¬ Enters (middle w) (frame (unary B w) xs) := by
  intro e
  obtain ⟨f,_,sub⟩ := frameMatch s.size (EightGreen.noTag c) e
  exact straight (f 0) (sub 0)

theorem before (s : Payload w) : TreeLegal 10 ((pre w).map real) := by
  have h : Legal Enters (fun T => T.nodes.length) 10 (pre w) := by
    refine ⟨?_,?_,?_,?_,?_,by simp,trivial⟩
    · dsimp only
      rw [T5.frameSize s.size]; decide
    · intro U m e
      rcases List.mem_cons.mp m with rfl|k
      · have : 5 ≤ 4 := (frameMatch s.size (EightGreen.noTag branchClear) e).le
        contradiction
      obtain rfl := List.mem_singleton.mp k
      have : 5 ≤ 4 := (frameMatch s.size (EightGreen.noTag edgesClear) e).le
      contradiction
    · dsimp only
      rw [middle,T5.frameSize s.size]; decide
    · intro U m
      obtain rfl := List.mem_singleton.mp m
      apply middleOut s edgesClear
      intro i
      rcases (by decide : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3) i with rfl|rfl|rfl|rfl
      · exact line 1
      · exact line 1
      · exact line 0
      exact line 0
    dsimp only
    rw [T5.frameSize s.size]; decide
  exact transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) h

theorem permitted (r : Shift.Order p Y w) (h : U ∈ pre w) : Wide p Y w (real U) := by
  simp only [pre,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact wideValid r (xs:=gs 5) (fun _ => Eight.green) (by decide)
  · exact wideValid r branchClear (by decide)
  exact wideValid r edgesClear (by decide)

theorem separate (s : Payload w) (h : U ∈ pre w) (i : Item) : ¬ Enters U (out w i) := by
  have choice : U = middle w ∨ U ∈ NineQuad.front (unary B w) := by
    simp only [pre,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact .inr (.head _)
    · exact .inl rfl
    exact .inr (.tail _ (.head _))
  cases i with
  | leaves n =>
    rcases choice with rfl|m
    · apply middleOut s (clear (n-4))
      intro i
      cases i using Fin.cases with
      | zero => exact line _
      | succ => exact line 0
    obtain ⟨k,us,c,eq⟩ := asQuad (n-4)
    rw [out,eq]
    exact NineQuad.noQuad s m c
  | three xs c =>
    rcases choice with rfl|m
    · intro e
      have : 4 ≤ 3 := (frameMatch s.size (EightGreen.noTag (tripleClear c)) e).le
      contradiction
    exact NineQuad.few s m (by decide : 3 ≤ 3) (EightGreen.noTag (tripleClear c))

end Four

theorem noFour (r : Shift.Order p Y w) {T : Small.Bi} {rest : List Small.Bi}
    (opt : Phase.Best 10 (Wide p Y w) (T::rest))
    (sub : E (real (frame (unary B w) (arms (unary C (leaf C)) (gs 3)))) T) : False := by
  have sz : (real (Four.target w)).n = 10 := Four.dim r.payload 1
  have fwd : E (real (Four.target w)) T := sub
  have le := ProfileTrees.mono fwd
  have rev := DUnique.reverse fwd (by have := opt.1.1; omega)
  obtain ⟨after,legal,len,each⟩ := run r.payload (Four.old w) (Four.out w)
    (Four.paid r.payload) (Four.reflect r.payload) opt.1.2.2 (fun U m =>
      Four.classify r (opt.2.1 _ (.tail _ m))
        (fun e => opt.1.2.1 U m (ProfileTrees.law.trans rev e)))
  have post : TreeLegal (10+((Four.pre w).map real).length) after := legal
  have joined := DecimalExchange.join (Four.before r.payload) post (by
    intro U h V k e
    obtain ⟨X,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,rfl⟩ := each V k
    exact Four.separate r.payload m i ((NativeBranches.exact ..).mpr e))
  have cap := (peakSpec 10 (Wide p Y w)).2 _ joined (by
    intro U m
    rcases List.mem_append.mp m with l|l
    · obtain ⟨X,k,rfl⟩ := List.mem_map.mp l
      exact Four.permitted r k
    obtain ⟨i,rfl⟩ := each U l
    exact Four.valid r i)
  have size : (T::rest).length = peak 10 (Wide p Y w) := opt.2.2
  rw [List.length_append,len,List.length_map,show (Four.pre w).length = 3 from rfl] at cap
  rw [List.length_cons] at size
  omega

#print axioms noFour
end TreeThree.Tenth
