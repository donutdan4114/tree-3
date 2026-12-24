import TreeThree.StarSizes
import TreeThree.StarForms

/-! An explicit finite set of possibilities for the second triple.
The indices 0, 1, 2 on an arm mean a new leaf at the centre, a new
unary root and a new leaf below an old leaf, respectively. -/
noncomputable section
namespace TreeThree.StarList
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize up upSize)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open TrioNext (Opt)
open StarWarm (leaves)
open MixOrder (Both)
variable {d : Nat} {T U V : Tree 1} {x y : Trio} {xs : List Trio}

def seven : Fin 7 → Fin 3 → Fin 3 :=
  ![![1,1,1],![1,1,2],![1,2,2],![2,2,2],![0,1,1],![0,1,2],![0,2,2]]

private def perms : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]

private theorem injective (i) : Function.Injective (perms i) := by
  revert i
  decide

private theorem sort (a b c : Fin 3) :
    (a=0 ∧ b=0) ∨ (a=0 ∧ c=0) ∨ (b=0 ∧ c=0) ∨
      ∃ r s, ∀ i, ![a,b,c] i = seven r (perms s i) := by
  revert a b c
  decide

def arm (d : Nat) : Fin 3 → Tree 1 :=
  ![bush (d+1),up (bush d),StarForms.Elong d]

theorem armSize (big : 2 ≤ d) (i) : (arm d i).n = (bush d).n+1 := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · change (bush (d+1)).n = _
    rw [bushSize,bushSize,Nat.add_assoc]
  · change (up (bush d)).n = _
    rw [upSize,Nat.add_comm]
  exact StarForms.elongatedSize big

theorem label (big : 2 ≤ d) (h : E (bush d) T) (size : T.n = (bush d).n+1) :
    ∃ i, E T (arm d i) := by
  rcases StarForms.classify big h size with a|b|c
  · exact ⟨0,a⟩
  · exact ⟨1,b⟩
  exact ⟨2,c⟩

abbrev Index := Fin 7 ⊕ (Fin 2 × Fin 3)

theorem thirteen : Fintype.card Index = 13 := by simp [Index]

def row : Index → Trio
  | .inl r => arm leaves ∘ seven r
  | .inr (i,j) => ![bush leaves,arm leaves i.succ,arm (leaves+1) j]

private theorem vecCost (I J K : Tree 1) : cost ![I,J,K] = I.n+J.n+K.n := rfl

theorem rowCost (r : Index) : cost (row r) = Trio.initial+1 := by
  cases r with
  | inl r =>
    change (arm leaves (seven r 0)).n + (arm leaves (seven r 1)).n +
      (arm leaves (seven r 2)).n = _
    simp only [armSize (by decide : 2 ≤ leaves),bushSize]
    decide
  | inr r =>
    obtain ⟨i,j⟩ := r
    rw [row,vecCost]
    rw [armSize (by decide : 2 ≤ leaves),armSize (by decide : 2 ≤ leaves+1),bushSize,bushSize]
    decide

theorem equalArms (opt : Opt Trio.initial Three (y::x::xs))
    (size : ∀ i, (x i).n = 281474976710656) : ∃ r, Match x (row (.inl r)) := by
  have big : 2 ≤ leaves := by decide
  have high := StarHigh.high (pre:=[y]) opt (by change 1 < Trio.initial; decide)
  have sz (i) : (x i).n = (bush leaves).n+1 := by rw [size,bushSize]; rfl
  choose f hf using fun i => label big (high i) (sz i)
  have receive (i) (h : f i = 0) : E (bush (leaves+1)) (x i) := by
    have m := TrioNext.reverse (hf i) ((sz i).trans (armSize big _).symm)
    rw [h] at m
    exact m
  have avoid (i j k : Fin 3) (inj : Function.Injective (![i,j,k] : Fin 3 → Fin 3))
      (l : f i = 0) (r : f j = 0) : False := by
    apply opt.1.2.1 x List.mem_cons_self
    apply TrioNext.law.trans (StarOpening.first opt).1
    refine ⟨![i,j,k],inj,?_⟩
    intro u
    rcases (by decide : ∀ u : Fin 3, u=0 ∨ u=1 ∨ u=2) u with rfl|rfl|rfl
    · exact receive i l
    · exact receive j r
    exact high k
  rcases sort (f 0) (f 1) (f 2) with ⟨a,b⟩|⟨a,c⟩|⟨b,c⟩|⟨r,s,g⟩
  · exact (avoid 0 1 2 (by decide) a b).elim
  · exact (avoid 0 2 1 (by decide) a c).elim
  · exact (avoid 1 2 0 (by decide) b c).elim
  refine ⟨r,perms s,injective s,?_⟩
  intro i
  change E (x i) (arm leaves (seven r (perms s i)))
  rw [← g]
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> exact hf _

theorem unequalArms (both : Both x ![bush leaves,U,V])
    (a : E (bush leaves) U) (l : U.n = 281474976710656) (miss : ¬ E (bush (leaves+1)) U)
    (b : E (bush (leaves+1)) V) (r : V.n = 281474976710657) :
    ∃ z, Match x (row (.inr z)) := by
  have c : U.n = (bush leaves).n+1 := by rw [l,bushSize]; rfl
  have f : V.n = (bush (leaves+1)).n+1 := by rw [r,bushSize]; rfl
  obtain ⟨i,h⟩ := label (by decide) a c
  obtain ⟨j,g⟩ := label (by decide) b f
  cases i using Fin.cases with
  | zero => exact (miss (TrioNext.reverse h (by rw [l,bushSize]; rfl))).elim
  | succ i =>
    refine ⟨(i,j),TrioNext.law.trans both.1 ?_⟩
    rw [row]
    exact MixOrder.vec (ProfileTrees.law.refl _) h g

/-- Every second move in an optimum has one of the thirteen shapes.
The converse and the number actually attained are left open. -/
theorem second (opt : Opt Trio.initial Three (y::x::xs)) :
    ∃ r : Index, Both x (row r) := by
  have cover : ∃ r : Index, Match x (row r) := by
    rcases StarSizes.second opt with size|⟨_,_,both,a,l,m,b,r⟩
    · obtain ⟨i,h⟩ := equalArms opt size
      exact ⟨.inl i,h⟩
    obtain ⟨i,h⟩ := unequalArms both a l m b r
    exact ⟨.inr i,h⟩
  obtain ⟨i,h⟩ := cover
  have eq := Second.secondCost (show TagTail.Rule Three 9 from .inr ⟨rfl,rfl⟩) opt
  exact ⟨i,h,TagTail.reverseMatch h (eq.trans (rowCost i).symm)⟩

#print axioms armSize
#print axioms label
#print axioms thirteen
#print axioms rowCost
#print axioms equalArms
#print axioms unequalArms
#print axioms second
end TreeThree.StarList
end
