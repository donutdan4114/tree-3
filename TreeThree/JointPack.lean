import TreeThree.JointBase
import TreeThree.ExtraSplit

/-! A triple with one unmarked arm keeps that arm. In the remaining
case all three arms go into a single middle tree. -/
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

def Marked (k : Nat) (x : Trio) := ∀ i, E (B k) (x i) ∨ E (J k) (x i)
theorem Marked.map (a : Marked k x) (e : Match x y) : Marked k y := by
  obtain ⟨f,inj,s⟩ := e
  intro j
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective inj j
  exact (a i).imp (fun h => ProfileTrees.law.trans h (s i))
    (fun h => ProfileTrees.law.trans h (s i))

def Box (k : Nat) (T : Tree 1) :=
  E (J k) T ∧ ¬ E (B k) T ∧ (J k).n < T.n

def output (k : Nat) (T : Tree 1) := ![J k,T,B k]

theorem Box.one (hk : 6 ≤ k) (a : Box k T) : HighOne k (output k T) := by
  have h := MixedWarm.kitX hk
  refine ⟨?_,h.bn,a.2.1,ProfileTrees.law.refl _⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact h.nh
  · exact ProfileTrees.law.trans h.nh a.1
  exact fitsA _

theorem Box.mark (a : Box k T) : Marked k (output k T) := by
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact .inr (ProfileTrees.law.refl _)
  · exact .inr a.1
  exact .inl (ProfileTrees.law.refl _)

theorem Box.sep (hk : 6 ≤ k) (a : Box k T) (good : Good k y) : ¬ Match y (output k T) := by
  intro e
  have one := a.one hk
  rcases good.2 with l|⟨_,r|⟨i,h,big⟩⟩
  · exact one.few (l.map e)
  · have bad : ¬ E (J k) (B k) := fun g =>
      (MixedWarm.kitX hk).bn (TrioNext.reverse g (by rw [jSize,bSize]))
    exact bad ((show High (J k) y from r).map e 2)
  obtain ⟨f,_,s⟩ := e
  have u := s i
  rw [one.fixed (ProfileTrees.law.trans h u)] at u
  exact not_le_of_gt big (ProfileTrees.mono u)

theorem Box.compare (hk : 6 ≤ k) (a : Box k T) (b : Box k U)
    (e : Match (output k T) (output k U)) : E T U := by
  rcases ((a.one hk).project (b.one hk) e).2 with h|h
  · exact h.2
  exact (noSmall a.2.2 h.2).elim

structure Raw (k : Nat) (x : Trio) : Prop where
  all : High (A k) x
  few : ¬ Two (B k) x
  miss : ¬ Marked k x
  large : StarSpare.Two (B k) x

theorem raw (hk : 6 ≤ k) (h : E (A k) T) (b : ¬ E (B k) T) (m : ¬ E (J k) T)
    (u : ¬ E (B k) U ∨ ¬ E (B k) V) : Raw k (low (J k) T U V) := by
  have r := MixedWarm.kitX hk
  have high (W : Tree 1) := ProfileTrees.law.trans r.nh (left _ W)
  have large (W : Tree 1) : (B k).n < (fork (J k) W).n := by
    rw [bSize,forkSize,jSize]
    omega
  refine ⟨?_,?_,fun a => (a 0).elim b m,1,2,by decide,large U,large V⟩
  · intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact h
    · exact high U
    exact high V
  have only (i) (e : E (B k) (low (J k) T U V i)) :
      i=1 ∧ E (B k) U ∨ i=2 ∧ E (B k) V := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact (b e).elim
    · exact .inl ⟨rfl,Classical.byContradiction fun g => Extra.noFork hk r.bn g e⟩
    exact .inr ⟨rfl,Classical.byContradiction fun g => Extra.noFork hk r.bn g e⟩
  rintro ⟨i,j,n,g,l⟩
  rcases only i g with ⟨rfl,a⟩|⟨rfl,a⟩ <;> rcases only j l with ⟨rfl,c⟩|⟨rfl,c⟩
  · exact n rfl
  · exact u.elim (· a) (· c)
  · exact u.elim (· c) (· a)
  exact n rfl

theorem Raw.noBox (a : Raw k x) (T : Tree 1) : ¬ Match x (output k T) := by
  intro e
  obtain ⟨i,j,ne,h,l⟩ := a.large.map e
  have last (i) (b : (B k).n < (output k T i).n) : i = 1 := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · change (B k).n < (J k).n at b
      rw [bSize,jSize] at b
      omega
    · rfl
    exact (Nat.lt_irrefl _ b).elim
  exact ne ((last i h).trans (last j l).symm)
#print axioms Marked.map
#print axioms Box.one
#print axioms Box.mark
#print axioms Box.sep
#print axioms Box.compare
#print axioms raw
#print axioms Raw.noBox
end TreeThree.JointPack
end
