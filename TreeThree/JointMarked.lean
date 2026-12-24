import TreeThree.JointReflect
import TreeThree.UpperPack

/-! The marked triples have either no upper arm or exactly one.
The second case needs a code only for the upper arm. -/
noncomputable section
namespace TreeThree.JointPack
open TreeResearch
open ProfileTrees (E)
open RayShape (node project child bush bushSize up)
open StarWarm (A B J X fitsA leaves noSmall)
open UnaryWarm (aSize bSize jSize)
open GuardPair (fork forkSize left right)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open StarSpare (High pack)
open StarTypes (Two low)
open Slot (HighOne)
open JointWarm (Good CodeWith)
open TrioMore (Three)
variable {k i j n : Nat} {T U V W L M P T' U' V' W' : Tree 1} {x y p q z : Trio}
  {I : Trio → Tree 1 → Prop}

theorem only (all : High (A k) x) (mark : Marked k x)
    (a : ¬ Match ![B k,B k,A k] x) {i} (h : E (B k) (x i)) :
    ∃ U V, Both x ![x i,U,V] ∧ ¬ E (B k) U ∧ ¬ E (B k) V ∧ E (J k) U ∧ E (J k) V := by
  obtain ⟨U,V,g⟩ := MixOrder.orient x i
  have arms := all.map g.1
  have m := mark.map g.1
  have u : ¬ E (B k) U :=
    fun e => a (TrioNext.law.trans (MixOrder.vec h e (arms 2)) g.2)
  have v : ¬ E (B k) V :=
    fun e => a (TrioNext.law.trans (MixOrder.either h (.inr ⟨e,arms 1⟩)) g.2)
  exact ⟨U,V,g,u,v,(m 1).resolve_left u,(m 2).resolve_left v⟩

theorem pure (all : High (A k) x) (mark : Marked k x)
    (a : ¬ Match ![B k,B k,A k] x) (b : ¬ Match ![B k,J k,J k] x) (i) :
    ¬ E (B k) (x i) ∧ E (J k) (x i) := by
  have miss : ¬ E (B k) (x i) := by
    intro h
    obtain ⟨_,_,g,_,_,l,r⟩ := only all mark a h
    exact b (TrioNext.law.trans (MixOrder.vec h l r) g.2)
  exact ⟨miss,(mark i).resolve_left miss⟩

def Plain (k : Nat) (M : Tree 1) (x : Trio) (T : Tree 1) :=
  (∀ i, ¬ E (B k) (x i)) ∧ (∀ i, ¬ E M (x i)) ∧ T = pack M x

theorem plain (hk : 6 ≤ k) (pay : 10*(k+3) ≤ MixedDelay.copies)
    (j : E (J k) M) (m : ¬ E (B k) M) (s : M.n ≤ 3*k+10) :
    Kit k (B k) ![J k,J k,M] (Plain k M) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x all mark a b g
    have h := pure all mark a b
    exact ⟨pack M x,fun i => (h i).1,fun _ e => g
      (StarSpare.send (fun i => (h i).2) e),rfl⟩
  · rintro x T ⟨l,_,rfl⟩
    have h : E M (pack M x) := child (Fin.cons M x : Fin 4 → Tree 1) 0
    refine ⟨ProfileTrees.law.trans j h,Extra.upperMiss (by omega) ?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact m
      | succ i => exact l i
    have := ProfileTrees.mono j
    rw [StarSpare.packSize]
    omega
  · rintro x T ⟨_,_,rfl⟩
    change (J k).n+(pack M x).n+(B k).n ≤ _
    rw [jSize,StarSpare.packSize,bSize]
    have := Nat.le_mul_of_pos_left (cost x) MixedDelay.positive
    omega
  · rintro x T L ⟨_,_,rfl⟩ e
    exact SecondLift.branchDive (by decide : 2 ≤ 4) e
  rintro x T y L ⟨_,_,rfl⟩ ⟨_,miss,rfl⟩ e
  exact StarSpare.unpack miss e

theorem upper (code : Upper k M I) :
    Kit k (J k) ![B k,J k,M] I := by
  refine ⟨?_,code.box,code.price,code.branch,code.back⟩
  intro x all mark a b g
  have some : ∃ i, E (B k) (x i) := by
    by_contra! m
    exact b (StarSpare.send (fun i => (mark i).resolve_left (m i))
      ((mark 0).resolve_left (m 0)))
  obtain ⟨i,h⟩ := some
  obtain ⟨T,V,l,t,v,j,y⟩ := only all mark a h
  refine code.choose l h ?_ t v ?_ ?_
  · exact fun u => b (TrioNext.law.trans (MixOrder.vec u j y) l.2)
  · exact fun u => g (TrioNext.law.trans (MixOrder.either h (.inr ⟨y,u⟩)) l.2)
  exact fun u => g (TrioNext.law.trans (MixOrder.vec h j u) l.2)

#print axioms only
#print axioms pure
#print axioms plain
#print axioms upper
end TreeThree.JointPack
end
