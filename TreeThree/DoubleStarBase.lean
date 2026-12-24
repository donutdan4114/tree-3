import TreeThree.ChoiceArm
import TreeThree.FiveRows

/-! Two images are available for every marked row. The other rows
have only a single image and are more expensive to replay. -/
noncomputable section
namespace TreeThree.DoubleStar
open TreeResearch
open ProfileTrees (E)
open RayShape (bush up upIn upSize extend)
open StarWarm (A B J high fitsA more leaves)
open GuardPair (fork left forkSize)
open UnaryWarm (aSize bSize jSize cost3)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open StarSpare (High)
open StarTypes (Two low)
open MixOrder (Both)
open JointPack (Marked)
open ChoiceArm (χ fits)
variable {k n m i s t : Nat} {b c : Bool} {T U V W T' U' V' W' : Tree 1}
  {x y z p q : Trio} {xs ys pre : List Trio}

structure Star (k : Nat) (x : Trio) (n : Nat) (T V : Tree 1) : Prop where
  orient : Both x ![bush (k+2+n),T,V]
  t : ¬ E (B k) T
  v : ¬ E (B k) V
  l : E (J k) T
  r : E (J k) V

def wrap (T : Tree 1) := up (up T)

inductive Image (k : Nat) (x : Trio) : Trio → Prop where
  | low {T U V} : Both x ![T,U,V] → ¬ E (A k) T →
      Image k x (StarTypes.low (B k) T U V)
  | raw {T U V} : Both x ![T,U,V] → E (A k) T → ¬ E (B k) T → ¬ E (J k) T →
      (¬ E (B k) U ∨ ¬ E (B k) V) → Image k x (StarTypes.low (J k) (wrap T) U V)
  | star {n T V} (b : Bool) : Star k x n T V → Image k x ![χ k n b,T,V]

theorem Star.mark (h : Star k x n T V) (b : Bool) : Marked k ![χ k n b,T,V] := by
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact .inl (fits _ _ _)
  · exact .inr h.l
  exact .inr h.r

theorem allHigh (h : Marked k x) : High (A k) x := by
  intro i
  exact (h i).elim (ProfileTrees.law.trans (fitsA k)) (ProfileTrees.law.trans (high _ _))

theorem Star.only (h : Star k x n T V) {i : Fin 3} (e : E (B k) (![χ k m b,T,V] i)) : i = 0 := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · rfl
  · exact (h.t e).elim
  exact (h.v e).elim

theorem Star.few (h : Star k x n T V) (b : Bool) : ¬ Two (B k) ![χ k n b,T,V] := by
  rintro ⟨i,j,ne,s,t⟩
  exact ne ((h.only s).trans (h.only t).symm)

theorem liftJ (hk : 6 ≤ k) (h : ¬ E (J k) T) : ¬ E (J k) (wrap T) :=
  fun e => h (SecondLift.branchDive (by omega : 2 ≤ k+1)
    (SecondLift.branchDive (by omega : 2 ≤ k+1) e))

theorem rawFacts (hk : 6 ≤ k) (h : E (A k) T) (s : ¬ E (B k) T) (j : ¬ E (J k) T)
    (a : ¬ E (B k) U ∨ ¬ E (B k) V) : JointPack.Raw k (low (J k) (wrap T) U V) :=
  JointPack.raw hk (ProfileTrees.law.trans h (ProfileTrees.law.trans (upIn _) (upIn _)))
    (fun e => s (SecondLift.branchDive (by omega : 2 ≤ k+2)
      (SecondLift.branchDive (by omega : 2 ≤ k+2) e))) (liftJ hk j) a

theorem fixed {f : Fin 3 → Fin 3} (inj : Function.Injective f) (z : f 0 = 0)
    (s : ∀ i, E (![W,T,V] i) (![W',T',V'] (f i))) :
    E W W' ∧ ((E T T' ∧ E V V') ∨ E T V' ∧ E V T') := by
  have a := s 0
  rw [z] at a
  refine ⟨a,?_⟩
  have i := inj.ne (by decide : (0:Fin 3) ≠ 1)
  have t := inj.ne (by decide : (0:Fin 3) ≠ 2)
  have w := inj.ne (by decide : (1:Fin 3) ≠ 2)
  have g := s 1
  have q := s 2
  rcases (by omega : (f 1 = 1 ∧ f 2 = 2) ∨ (f 1 = 2 ∧ f 2 = 1)) with ⟨p,u⟩|⟨p,u⟩
  · rw [p] at g
    rw [u] at q
    exact .inl ⟨g,q⟩
  rw [p] at g
  rw [u] at q
  exact .inr ⟨g,q⟩

theorem Star.project (h : Star k y m T' V') (e : Match ![χ k n b,T,V] ![χ k m c,T',V']) :
    E (χ k n b) (χ k m c) ∧ ((E T T' ∧ E V V') ∨ E T V' ∧ E V T') := by
  obtain ⟨f,inj,s⟩ := e
  exact fixed inj (h.only (ProfileTrees.law.trans (fits k n b) (s 0))) s

theorem Star.double (h : Star k x n T V) :
    ¬ Match ![χ k n false,T,V] ![χ k n true,T,V] :=
  fun e => ChoiceArm.separate k n (h.project e).1

theorem Star.small (h : Star k x n T V) (b : Bool) : cost ![χ k n b,T,V] ≤ cost x+2 := by
  rw [cost3,h.orient.price]
  have := ChoiceArm.price k n b
  omega

#print axioms Star.mark
#print axioms allHigh
#print axioms Star.only
#print axioms Star.few
#print axioms liftJ
#print axioms rawFacts
#print axioms fixed
#print axioms Star.project
#print axioms Star.double
#print axioms Star.small
end TreeThree.DoubleStar
end
