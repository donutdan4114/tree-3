import TreeThree.MarkedNextShield

/-! Replay of the complex game after its first double. The first arm
of a mixed pair is padded by blue leaves. Each all-green forest is
stored under a single marker and paired with the original green side. -/
namespace TreeThree.MarkedNext
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (Outside Inside peak peakSpec Affordable)
open Small (E)
open Shift (Payload Clean)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter frameMatch main)

variable {p Y T U : Small.Bi} {w z X A D : Bi} {t n m : Nat}
  {xs : Fin n → Bi} {ys : Fin m → Bi}

open NineMix (blueMatch blueEnter)
variable {F V W Z : Bi}


inductive Item (A V : Bi) where
  | plain {n : Nat} (xs : Fin n → Bi) (clear : ∀ j, ¬Has (xs j))
  | mixed (X W : Bi) (b : Has X) (c : Clean X) (d : ¬Has W)
      (miss : Enters A X → Enters V W → False)

namespace Item

def old (w : Bi) : Item A V → Bi
  | .plain us .. => frame (unary B w) us
  | .mixed X W .. => duo w X W

def out (w : Bi) : Item A V → Bi
  | .plain us .. => duo w (box A us) V
  | .mixed X W .. => duo w (shield (count A) X) W

theorem valid (r : Shift.Order p Y w) (a : Clean A) (v : ¬Has V) (i : Item A V) :
    Double p Y w (real (i.out w)) := by
  cases i with
  | plain us d => exact duoValid r (boxClean a d) v
  | mixed X W _ c d _ => exact duoValid r (shieldClean _ c) d

theorem price (s : Payload w) (i : Item A V) :
    (i.out w).nodes.length ≤ (i.old w).nodes.length + (A.nodes.length+V.nodes.length+3) := by
  cases i with
  | plain us _ =>
    rw [old,out,duoSize s,T5.frameSize s.size,boxSize]
    omega
  | mixed X W _ _ _ _ =>
    rw [old,out,duoSize s,duoSize s,shieldSize,count]
    omega

theorem reflect (s : Payload w) (a : Clean A) (v : ¬Has V) {i j : Item A V}
    (e : Enters (i.out w) (j.out w)) : Enters (i.old w) (j.old w) := by
  cases i with
  | plain us d =>
    cases j with
    | plain vs f =>
      have g := duoOrder s (boxBlue A us) (boxClean a f) v e
      exact frameEnter (boxOrder f g.1) _
    | mixed X W b c d miss =>
      have g := duoOrder s (boxBlue A us) (shieldClean _ c) d e
      exact (miss (unwrap b (into (main _) g.1)) g.2).elim
  | mixed X W b c d miss =>
    have h := shieldBlue (by have := countBig A; omega : 0 < count A) X
    cases j with
    | plain vs f =>
      have g := duoOrder s h (boxClean a f) v e
      exact (noBox (countBig A) (countCost A X) f g.1).elim
    | mixed Z U b' c' d' miss' =>
      have g := duoOrder s h (shieldClean _ c') d' e
      exact duoEnter w (DiagonalNext.cancel g.1) g.2

theorem block (s : Payload w) (a : Clean A) (v : ¬Has V) (i : Item A V)
    {k : Nat} (many : 2 ≤ k) (big : A.nodes.length + 2 < (shield k D).nodes.length)
    (sub : Enters A D) (hit : Enters V Z) : ¬ Enters (duo w (shield k D) Z) (i.out w) := by
  intro e
  have h := shieldBlue (by omega : 0 < k) D
  cases i with
  | plain us d => exact noBox many big d (duoOrder s h (boxClean a d) v e).1
  | mixed X W b c d miss =>
    have g := duoOrder s h (shieldClean _ c) d e
    exact miss (into sub (unwrap b g.1)) (into hit g.2)

end Item

theorem chooseItem (r : Shift.Order p Y w) (game : Complex p Y w T)
    (no : ¬ E (real (duo w A V)) T) :
    ∃ i : Item A V, SameTree (i.old w) T := by
  rcases complexCases r game with ⟨_,us,c,_,e⟩|⟨X,W,b,c,d,e⟩
  · exact ⟨.plain us c,e⟩
  exact ⟨.mixed X W b c d (fun a v =>
    no (ProfileTrees.law.trans ((NativeBranches.exact ..).mp (duoEnter w a v)) e.1)),e⟩

theorem replayDouble (r : Shift.Order p Y w) (a : Clean A) (v : ¬Has V) {rest : List Small.Bi}
    (ok : TreeLegal t rest) (all : ∀ U ∈ rest, Complex p Y w U ∧ ¬ E (real (duo w A V)) U) :
    ∃ after, TreeLegal (t + (A.nodes.length+V.nodes.length+3)) after ∧
      after.length = rest.length ∧ ∀ R ∈ after, ∃ (i : Item A V) (U : Small.Bi),
        R = real (i.out w) ∧ U ∈ rest ∧ SameTree (i.old w) U := by
  induction rest generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T rest ih =>
    obtain ⟨i,e⟩ := chooseItem r (all T (.head _)).1 (all T (.head _)).2
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    rw [show t+1+(A.nodes.length+V.nodes.length+3) = t+(A.nodes.length+V.nodes.length+3)+1
      by omega] at leg
    refine ⟨real (i.out w)::ys,⟨?_,?_,leg⟩,by simp [len],?_⟩
    · exact (Item.price r.payload i).trans
        (Nat.add_le_add_right ((ProfileTrees.mono e.1).trans ok.1) _)
    · intro U m cmp
      obtain ⟨j,Z,rfl,mem,f⟩ := each U m
      have sub := Item.reflect r.payload a v (i:=i) (j:=j) ((NativeBranches.exact ..).mpr cmp)
      exact ok.2.1 Z mem (ProfileTrees.law.trans e.2
        (ProfileTrees.law.trans ((NativeBranches.exact ..).mp sub) f.1))
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨i,T,rfl,.head _,e⟩
    obtain ⟨j,Z,u,mem,f⟩ := each U m
    exact ⟨j,Z,u,.tail _ mem,f⟩

#print axioms Item.reflect
#print axioms Item.block
#print axioms replayDouble
end TreeThree.MarkedNext
