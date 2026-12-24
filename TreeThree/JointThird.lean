import TreeThree.JointSecond
import TreeThree.ThirdShape
import TreeThree.UpperPack

/-! Delay a whole family of triples after forcing the second row.
The bound on the third arm is only a payment condition. -/
noncomputable section
namespace TreeThree.JointForce
open TreeResearch
open ProfileTrees (E)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open TrioNext (Opt)
open StarWarm (A B J leaves)
open StarDelay (cut)
open StarSpare (High)
open MixOrder (Both)
open JointPack (Marked)
open MixedDelay (copies)
open JointWarm (Good CodeWith)
variable {k : Nat} {x y z u : Trio} {P M T U V : Tree 1} {xs pre : List Trio}

set_option exponentiation.threshold 1000

theorem monoRow (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::y::xs)) :
    Both y ![J k,J k,J k] := by
  have h := second opt
  rw [TwoRows.arms] at h
  subst k
  exact h

theorem delay (eq : k = leaves-1) (m : ¬ E (B k) M) (s : M.n ≤ 2^590) :
    PrefixReplay.Delayed ![B k,J k,M] := by
  have big : 6 ≤ k := by subst k; decide
  have small : k ≤ 2^48 := by subst k; decide
  obtain ⟨_,upper⟩ := UpperPack.make big small m s
  have h := repeatCode eq (JointPack.upper upper)
  have bn := (MixedWarm.kitX big).bn
  intro pre z xs opt early into
  match pre with
  | [] =>
    have a : StarTypes.Two (B k) ![B k,B k,A k] :=
      ⟨0,1,by decide,ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩
    obtain ⟨i,j,ne,u,v⟩ := a.map (TrioNext.law.trans (first eq opt).2 into)
    have only : ∀ i, E (B k) (![B k,J k,M] i) → i = 0 := by
      intro i e
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
      · rfl
      · exact (bn e).elim
      exact (m e).elim
    exact ne ((only i u).trans (only j v).symm)
  | [x] =>
    have a : High (J k) ![J k,J k,J k] := by
      intro i
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
        exact ProfileTrees.law.refl _
    have e : E (J k) (B k) := a.map (TrioNext.law.trans (monoRow eq opt).2 into) 0
    exact bn (TrioNext.reverse e (by rw [UnaryWarm.jSize,UnaryWarm.bSize]))
  | x::y::ls =>
    exact h (pre:=ls) opt (monoRow eq opt).1 early into

theorem forced (eq : k = leaves-1) (m : ¬ E (B k) M) (s : M.n ≤ 2^590)
    (opt : Opt Trio.initial Three xs) (ok : Three u) (into : Match u ![B k,J k,M]) :
    Profile.Present Match (xs.drop (cut Trio.initial)) u := by
  apply (delay eq m s).forced opt _ ok into
  have big : 2^590 ≤ cut Trio.initial :=
    Nat.pow_le_pow_right (by decide) (by decide : 590 ≤ 999*Trio.initial)
  change (B k).n+(J k).n+M.n ≤ _
  rw [UnaryWarm.bSize,UnaryWarm.jSize]
  have h : 2*(k+3) ≤ Trio.initial := by subst k; decide
  omega

def thirdRow (k : Nat) (b : Bool) : Trio :=
  ![if b then RayShape.up (B k) else RayShape.bush (k+3), J k, J k]

theorem thirdCost (eq : k = leaves-1) (b : Bool) :
    cost (thirdRow k b) = Trio.initial+2 := by
  have h : Trio.initial = 3*k+8 := by subst k; decide
  cases b <;> simp [thirdRow,cost,RayShape.upSize,RayShape.bushSize,
    UnaryWarm.jSize,UnaryWarm.bSize,h] <;> omega

theorem third (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::y::z::xs)) :
    ∃ b, Both z (thirdRow k b) := by
  have early : ([] : List Trio).length+2 < Trio.initial := by decide
  obtain ⟨all,a,b,price⟩ := data eq opt early
  have big : 6 ≤ k := by subst k; decide
  have cap : 3*k+10 ≤ 2^590 := by subst k; decide
  have tests (T : Tree 1) (m : ¬ E (B k) T) (s : T.n ≤ 3*k+10) : ¬ Match z ![B k,J k,T] :=
    delay eq m (s.trans cap) (pre:=[x,y]) opt (room early)
  have miss : ¬ Match ![J k,J k,J k] z := fun e => b (TrioNext.law.trans (monoRow eq opt).1 e)
  rcases ThirdShape.pick big price all (marked eq opt early) a miss tests with h|h
  · exact ⟨false,h⟩
  exact ⟨true,h⟩

#print axioms delay
#print axioms forced
#print axioms thirdCost
#print axioms third
end TreeThree.JointForce
end
