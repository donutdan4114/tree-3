import TreeThree.MarkedNextBase

/-! Replace each remaining side forest by a single tree. The marker
is the first singleton side that would otherwise have been played.
No later side contains that marker. -/
namespace TreeThree.MarkedNext
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (Outside Inside peak peakSpec Affordable)
open Small (E)
open Shift (Payload Clean)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter frameMatch main)

variable {p Y T U : Small.Bi} {w z X A D : Bi} {t n m : Nat}
  {xs : Fin n → Bi} {ys : Fin m → Bi}

inductive Piece (A : Bi) where
  | root
  | data {n : Nat} (xs : Fin n → Bi) (ok : ∀ j, Clean (xs j)) (free : ∀ j, ¬ Enters A (xs j))

def Piece.old (w : Bi) : Piece A → Bi
  | .root => unary B w
  | .data us .. => frame (unary B w) us

def Piece.out (w : Bi) : Piece A → Bi
  | .root => unary B w
  | .data us .. => pair (unary B w) (frame A us)

private theorem packed (a : Clean A) (c : ∀ i, Clean (xs i)) : Clean (frame A xs) := by
  have all (i) : Clean (arms A xs i) := by
    cases i using Fin.cases with
    | zero => exact a
    | succ i => exact c i
  exact ⟨T5.Good.node (fun i => (all i).1),T5.Good.node (fun i => (all i).2)⟩

theorem Piece.valid (r : Shift.Order p Y w) (a : Clean A) (i : Piece A) :
    Simple p Y w (real (i.out w)) := by
  cases i with
  | root => exact MarkedNext.root r
  | data us c _ => exact side r (packed a c)

theorem Piece.price (s : Payload w) (i : Piece A) :
    (i.out w).nodes.length ≤ (i.old w).nodes.length + (A.nodes.length+1) := by
  cases i with
  | root => exact Nat.le_add_right _ _
  | data us _ _ =>
    rw [old,out,T5Wide.pairSize s.size,T5.frameSize s.size,frame,GoucherSize.sizeGraft]
    simp only [List.finRange,List.map_ofFn]
    simp only [List.ofFn_succ,T5.main,T5.slot,Function.comp_def,List.sum_cons]
    omega

private theorem matchData (free : ∀ j, ¬ Enters A (ys j))
    (e : Enters (frame A xs) (frame A ys)) : Fits xs ys := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,d⟩
  · exact MixedOrder.cancel (z:=A) ⟨f,fun {_ _} => inj _ _,sub⟩
  cases i using Fin.cases with
  | zero => exact (Twin.larger _ _ d).elim
  | succ j => exact (free j (into (main _) d)).elim

theorem Piece.reflect (s : Payload w) (a : Clean A) {i j : Piece A}
    (e : Enters (i.out w) (j.out w)) : Enters (i.old w) (j.old w) := by
  cases i with
  | root =>
    cases j with
    | root => exact EChain.self _
    | data => exact main _
  | data us _ _ =>
    cases j with
    | root => exact (Twin.larger _ _ e).elim
    | data vs c free =>
      have d := T5Wide.pairOrder s.size ((packed a c).avoid s) e
      exact frameEnter (matchData free d) _

private theorem noDepth (free : ∀ i, ¬ Enters A (xs i)) :
    ¬ Enters (Twin.tag A) (frame A xs) := by
  intro e
  obtain ⟨i,d⟩ := Twin.below e
  cases i using Fin.cases with
  | zero =>
    have le : (unary C A).nodes.length ≤ A.nodes.length := EChain.mono d
    rw [T5.unarySize] at le
    omega
  | succ i => exact free i (into (SevenArms.up _) d)

theorem Piece.separate (s : Payload w) (a : Clean A) (i : Piece A)
    (h : Enters (Twin.tag A) X) : ¬ Enters (pair (unary B w) X) (i.out w) := by
  cases i with
  | root => exact Twin.larger _ _
  | data us c free =>
    exact fun e => noDepth free (into h (T5Wide.pairOrder s.size ((packed a c).avoid s) e))

theorem choosePiece (r : Shift.Order p Y w) (game : Game p Y w T)
    (no : ¬ E (real (pair (unary B w) A)) T) :
    ∃ i : Piece A, SameTree (i.old w) T := by
  rcases classify r game with e|⟨_,us,c,_,e⟩
  · exact ⟨.root,e⟩
  refine ⟨.data us c ?_,e⟩
  intro j cmp
  have hit : Enters (pair (unary B w) A) (frame (unary B w) us) :=
    frameEnter ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _,fun _ => cmp⟩ _
  exact no (ProfileTrees.law.trans ((NativeBranches.exact ..).mp hit) e.1)

theorem replay (r : Shift.Order p Y w) (a : Clean A) {rest : List Small.Bi}
    (ok : TreeLegal t rest) (all : ∀ U ∈ rest, Game p Y w U ∧ ¬ E (real (pair (unary B w) A)) U) :
    ∃ after, TreeLegal (t + (A.nodes.length+1)) after ∧ after.length = rest.length ∧
      ∀ V ∈ after, ∃ (i : Piece A) (U : Small.Bi), V = real (i.out w) ∧ U ∈ rest ∧
        SameTree (i.old w) U := by
  induction rest generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T rest ih =>
    obtain ⟨i,e⟩ := choosePiece r (all T (.head _)).1 (all T (.head _)).2
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    rw [show t+1+(A.nodes.length+1) = t+(A.nodes.length+1)+1 by omega] at leg
    refine ⟨real (i.out w)::ys,⟨?_,?_,leg⟩,by simp [len],?_⟩
    · exact (Piece.price r.payload i).trans
        (Nat.add_le_add_right ((ProfileTrees.mono e.1).trans ok.1) _)
    · intro U m cmp
      obtain ⟨j,Z,rfl,mem,f⟩ := each U m
      have sub := Piece.reflect r.payload a (i:=i) (j:=j) ((NativeBranches.exact ..).mpr cmp)
      exact ok.2.1 Z mem (ProfileTrees.law.trans e.2
        (ProfileTrees.law.trans ((NativeBranches.exact ..).mp sub) f.1))
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨i,T,rfl,.head _,e⟩
    obtain ⟨j,Z,u,mem,f⟩ := each U m
    exact ⟨j,Z,u,.tail _ mem,f⟩

#print axioms Piece.reflect
#print axioms Piece.price
#print axioms Piece.separate
#print axioms replay
end TreeThree.MarkedNext
