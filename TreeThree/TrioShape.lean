import TreeThree.TrioEnd

/-! The predicates for having at least one or at least two singleton
sides can each be expressed by excluding one fixed triple. -/
namespace TreeThree.Trio
open TreeResearch NativeBranches FundingShapes EJ
open MarkedNext (SameTree)
open QuadPhase (root)
open Shift (Payload)
open Small (E)
open GlobalExchange (Inside)
open MixedOrder (Fits frameEnter)
open Eleven (Triple)
open TrioPrune (full half heavy heavyHalf)

variable {w X Y A D : Bi} {T : Small.Bi}

def Pair (w : Bi) (T : Small.Bi) :=
  ∃ A D, ¬Has A ∧ ¬Has D ∧ A.nodes.length ≤ D.nodes.length ∧ SameTree (root w (low A D)) T

theorem flipLow (X Y : Bi) : Fits (low X Y) (low Y X) := by
  let f : Fin 3 → Fin 3 := ![0,2,1]
  refine ⟨f,by decide,?_⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl <;>
    exact EChain.self _

theorem pairOf (c : ¬Has X) (d : ¬Has Y) (e : SameTree (root w (low X Y)) T) : Pair w T := by
  rcases Nat.le_total X.nodes.length Y.nodes.length with h|h
  · exact ⟨X,Y,c,d,h,e⟩
  exact ⟨Y,X,d,c,h,ProfileTrees.law.trans ((NativeBranches.exact ..).mp
    (frameEnter (flipLow Y X) _)) e.1,ProfileTrees.law.trans e.2
      ((NativeBranches.exact ..).mp (frameEnter (flipLow X Y) _))⟩

theorem pairReal (w : Bi) (c : ¬Has X) (d : ¬Has Y) : Pair w (real (root w (low X Y))) := by
  have e := (NativeBranches.exact ..).mp (EChain.self (root w (low X Y)))
  exact pairOf c d ⟨e,e⟩

theorem pairExtend (s : Payload w) : Phase.Extends (Pair w) := by
  rintro T ⟨A,D,c,d,_,e⟩
  refine ⟨_,pairReal w c (QuadPhase.upGreen d),?_,ProfileTrees.law.trans e.2
    ((NativeBranches.exact ..).mp (frameEnter (selfLow (EChain.self A) (SevenArms.up D)) _))⟩
  change (root w (low A (unary C D))).nodes.length = _
  rw [←e.size,lowSize s,lowSize s,T5.unarySize]
  omega

theorem pairIff (s : Payload w) : Inside (Triple w) (fun U => ¬ E (real (full w)) U) = Pair w := by
  funext T
  apply propext
  constructor
  · rintro ⟨g,no⟩
    obtain ⟨a,p,f,e⟩ := QuadPhase.beginAt g
    have size : (a 0).nodes.length = 1 := by
      have pos := NineCover.pos (a 0)
      by_contra bad
      exact no (ProfileTrees.law.trans ((heavy s p).mpr (fun i =>
        Nat.le_trans (by omega : 2 ≤ (a 0).nodes.length) (f i))) e.1)
    have fit : Fits (low (a 1) (a 2)) a := by
      refine ⟨id,Function.injective_id,?_⟩
      intro i
      rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
      · exact DModel.green (p 0)
      · exact EChain.self _
      exact EChain.self _
    have cmp : Enters (root w (low (a 1) (a 2))) (root w a) := frameEnter fit _
    have sz : (root w (low (a 1) (a 2))).nodes.length = (root w a).nodes.length := by
      rw [lowSize s,QuadPhase.rootSize s,QuadPhase.total,size]
      omega
    exact pairOf (p 1) (p 2) ⟨ProfileTrees.law.trans ((NativeBranches.exact ..).mp cmp) e.1,
      ProfileTrees.law.trans e.2 ((NativeBranches.exact ..).mp (SevenArms.rev cmp sz))⟩
  rintro ⟨A,D,c,d,_,e⟩
  refine ⟨⟨low A D,lowPlain c d,e⟩,?_⟩
  intro h
  have bad : 2 ≤ 1 := (heavy s (lowPlain c d)).mp (ProfileTrees.law.trans h e.2) 0
  omega

theorem singleIff (s : Payload w) : Inside (Pair w) (fun U => ¬ E (real (half w)) U) = Single w := by
  funext T
  apply propext
  constructor
  · rintro ⟨⟨A,D,c,d,le,e⟩,no⟩
    have size : A.nodes.length = 1 := by
      have pos := NineCover.pos A
      by_contra bad
      exact no (ProfileTrees.law.trans ((heavyHalf s c d).mpr ⟨by omega,by omega⟩) e.1)
    have l := DModel.green c
    refine ⟨D,d,ProfileTrees.law.trans ((NativeBranches.exact ..).mp
      (frameEnter (selfLow l (EChain.self D)) _)) e.1,ProfileTrees.law.trans e.2
      ((NativeBranches.exact ..).mp (frameEnter (selfLow (SevenArms.rev l size.symm)
        (EChain.self D)) _))⟩
  rintro ⟨X,c,e⟩
  refine ⟨pairOf Eight.green c e,?_⟩
  intro h
  have bad : 2 ≤ 1 := ((heavyHalf s Eight.green c).mp (ProfileTrees.law.trans h e.2)).1
  omega

#print axioms pairReal
#print axioms pairExtend
#print axioms pairIff
#print axioms singleIff
end TreeThree.Trio
