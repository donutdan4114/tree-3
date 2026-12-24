import TreeThree.MiddleDelay
import TreeThree.SecondBetween

/-! The two possible size patterns on the second move of Three.
In the unequal case the middle arm must miss the larger star,
and the largest arm must contain it. -/
noncomputable section
namespace TreeThree.StarSizes
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize)
open QuadPhase (Trio Match cost)
open TrioMore (Three)
open TrioNext (Opt)
open StarWarm (leaves)
open MixOrder (Both)
variable {x y : Trio} {xs : List Trio}

private theorem order {A : Tree 1} (a : StarSpare.High A x)
    (two : StarSpare.Two A x) (eq : cost x = 3*A.n+3) :
    (∀ i, (x i).n = A.n+1) ∨
    ∃ C F : Tree 1, Both x ![A,C,F] ∧ C.n = A.n+1 ∧ F.n = A.n+2 := by
  obtain ⟨i,j,ne,l,r⟩ := two
  obtain ⟨k,inj⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3,
    Function.Injective (![k,i,j] : Fin 3 → Fin 3)) i j ne
  have both : Both x ![x k,x i,x j] := by
    apply MixOrder.both inj
    intro u
    rcases (by decide : ∀ u : Fin 3, u=0 ∨ u=1 ∨ u=2) u with rfl|rfl|rfl <;> rfl
  have total := both.price
  have low := ProfileTrees.mono (a k)
  by_cases h : (x k).n = A.n
  · right
    have back := TrioNext.reverse (a k) h.symm
    rcases (by omega : (x i).n = A.n+1 ∨ (x j).n = A.n+1) with small|small
    · exact ⟨x i,x j,⟨TrioNext.law.trans both.1
        (MixOrder.vec back (ProfileTrees.law.refl _) (ProfileTrees.law.refl _)),
        TrioNext.law.trans (MixOrder.vec (a k) (ProfileTrees.law.refl _)
          (ProfileTrees.law.refl _)) both.2⟩,small,by omega⟩
    exact ⟨x j,x i,⟨TrioNext.law.trans both.1 (MixOrder.either back
      (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩)),
      TrioNext.law.trans (MixOrder.either (a k)
      (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩)) both.2⟩,small,by omega⟩
  left
  intro u
  obtain ⟨v,rfl⟩ := Finite.surjective_of_injective inj u
  rcases (by decide : ∀ v : Fin 3, v=0 ∨ v=1 ∨ v=2) v with rfl|rfl|rfl
  · change (x k).n = _
    omega
  · change (x i).n = _
    omega
  change (x j).n = _
  omega

theorem second (opt : Opt Trio.initial Three (y::x::xs)) :
    (∀ i, (x i).n = 281474976710656) ∨
    ∃ C F : Tree 1, Both x ![bush leaves,C,F] ∧
      E (bush leaves) C ∧ C.n = 281474976710656 ∧ ¬ E (bush (leaves+1)) C ∧
      E (bush (leaves+1)) F ∧ F.n = 281474976710657 := by
  have k : [y].length < Trio.initial := by change 1 < Trio.initial; decide
  have all : StarSpare.High (bush leaves) x := StarHigh.high (pre:=[y]) opt k
  have two := StarDelay.two (pre:=[y]) opt k
  have eq : cost x = 3*(bush leaves).n+3 :=
    (Second.secondCost (show TagTail.Rule Three 9 from .inr ⟨rfl,rfl⟩) opt).trans
      (by rw [bushSize]; decide)
  rcases order all two eq with sizes|⟨C,F,both,c,f⟩
  · left
    intro i
    rw [sizes,bushSize]
    rfl
  right
  rw [bushSize] at c f
  have cs : C.n ≤ 2*Trio.initial := by rw [c]; decide
  have fs : F.n ≤ 2*Trio.initial := by rw [f]; decide
  have miss : ¬ E (bush (leaves+1)) C := by
    intro g
    have small := TrioNext.reverse g (by rw [bushSize,c]; omega)
    have no : ¬ E (bush (leaves+1)) F := by
      intro h
      apply opt.1.2.1 x List.mem_cons_self
      apply TrioNext.law.trans (StarOpening.first opt).1
      apply TrioNext.law.trans _ both.2
      refine ⟨![1,2,0],by decide,?_⟩
      intro i
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
      · exact g
      · exact h
      exact ProfileTrees.law.refl (bush leaves)
    apply MiddleDelay.early (pre:=[y]) opt k fs cs no (.inr small)
    exact TrioNext.law.trans both.1 (MixOrder.either (ProfileTrees.law.refl _)
      (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩))
  have large : E (bush (leaves+1)) F := by
    exact Classical.byContradiction fun h =>
       MiddleDelay.early (pre:=[y]) opt k cs fs miss (.inl h) both.1
  exact ⟨C,F,both,all.map both.1 1,c,miss,large,f⟩

#print axioms second
end TreeThree.StarSizes
end
