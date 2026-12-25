import TreeThree.AfterSpikeList

/-! Each of the eight local candidates is admissible at the stated
price. Distinct indices give incomparable partners and incomparable
rows. This does not assert optimality of every admissible row. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open RayShape (node align tip chain bush up)
open GuardPair (fork)
open StarWarm (B J graft leaves noSmall)
open UnaryWarm (jSize bSize cost3)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike form)
open Inside (Rest)
open TrioNext (Opt)
variable {n d e : Nat} {i j : Fin 8} {x : Trio} {xs : List Trio}

private def arm : Fin 4 → Tree 1 :=
  ![bush 3,chain 3,up (bush 2),fork tip (chain 1)]

private theorem armSize (a : Fin 4) : (arm a).n = 4 := by
  rcases (by decide : ∀ b : Fin 4, b=0 ∨ b=1 ∨ b=2 ∨ b=3) a with rfl|rfl|rfl|rfl <;>
    simp [arm,GuardPair.forkSize]

private theorem equalRoots {f : Fin d → Tree 1} {g : Fin e → Tree 1}
    (m : E (node f) (node g)) (b : E (node g) (node f)) : d = e :=
  Nat.le_antisymm (RayShape.arity m (ProfileTrees.mono b)) (RayShape.arity b (ProfileTrees.mono m))

private theorem armLower {a b : Fin 4} (lt : a < b) (m : E (arm a) (arm b)) : False := by
  have r := TrioNext.reverse m (by rw [armSize,armSize])
  have cases : ∀ u v : Fin 4, u < v →
      (u=0 ∧ v=1) ∨ (u=0 ∧ v=2) ∨ (u=0 ∧ v=3) ∨
      (u=1 ∧ v=2) ∨ (u=1 ∧ v=3) ∨ (u=2 ∧ v=3) := by decide
  rcases cases a b lt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (by decide : 3 ≠ 1) (equalRoots m r)
  · exact (by decide : 3 ≠ 1) (equalRoots m r)
  · exact (by decide : 3 ≠ 2) (equalRoots m r)
  · exact RayShape.banPath 2 (GuardPair.down m)
  · exact (by decide : 1 ≠ 2) (equalRoots m r)
  exact (by decide : 1 ≠ 2) (equalRoots m r)

private theorem armDistinct {a b : Fin 4} (m : E (arm a) (arm b)) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (armLower h m).elim
  · exact h
  exact (armLower h (TrioNext.reverse m (by rw [armSize,armSize]))).elim

private def unaryIndex (a : Fin 4) : Fin 8 :=
  ![0,6,4,5] a

private theorem classify (n : Nat) (i : Fin 8) :
    (∃ a : Fin 4, i.val = a.val ∧ partner n i = graft (n+1) (arm a)) ∨
    (∃ a : Fin 4, i = unaryIndex a ∧ a ≠ 0 ∧ partner n i = up (form n a)) ∨
    (i = 7 ∧ partner n i = fork (J (n+1)) tip) := by
  have all : ∀ j : Fin 8, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by decide
  rcases all i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl ⟨0,rfl,rfl⟩
  · exact .inl ⟨1,rfl,rfl⟩
  · exact .inl ⟨2,rfl,rfl⟩
  · exact .inl ⟨3,rfl,rfl⟩
  · exact .inr (.inl ⟨2,rfl,by decide,rfl⟩)
  · exact .inr (.inl ⟨3,rfl,by decide,rfl⟩)
  · exact .inr (.inl ⟨1,rfl,by decide,rfl⟩)
  exact .inr (.inr ⟨rfl,rfl⟩)

theorem partnerValid (hn : 5 ≤ n) (i : Fin 8) :
    Big (n+1) (partner n i) ∧ ¬ E (spike n) (partner n i) := by
  rcases classify n i with ⟨a,_,eq⟩|⟨a,_,nz,eq⟩|⟨_,eq⟩ <;> rw [eq]
  · have h := armSize a
    exact ⟨PairStart.graftBig (by omega) (by omega) (StarWarm.smallNo (by omega)),
      OneSpare.noTwo (by simp) (StarWarm.smallNo (by omega))⟩
  · have u := raised hn nz
    exact ⟨u.1,u.2.1⟩
  have c : Inside.Clear n (fork (J (n+1)) tip) := by
    apply Inside.Clear.node (by omega : 2 < n+2)
    intro j
    rcases (by decide : ∀ a : Fin 2, a=0 ∨ a=1) j with rfl|rfl
    · exact Inside.Clear.least hn
    change Inside.Clear n tip
    exact Inside.Clear.small
      (noSmall (by rw [RayShape.tipSize,jSize]; omega : tip.n < (J (n+1)).n))
      (noSmall (by rw [RayShape.tipSize,bSize]; omega))
  exact ⟨⟨⟨GuardPair.left _ _,c.1⟩,by rw [GuardPair.forkSize,jSize,RayShape.tipSize]; omega⟩,
    fun u => c.2.1 (.inl u)⟩

theorem partnerDistinct (hn : 5 ≤ n) (m : E (partner n i) (partner n j)) : i=j := by
  have r := TrioNext.reverse m (by rw [partnerSize,partnerSize])
  rcases classify n i with ⟨a,ha,eq⟩|⟨a,ha,_,eq⟩|⟨ha,eq⟩ <;>
    rcases classify n j with ⟨b,hb,ez⟩|⟨b,hb,_,ez⟩|⟨hb,ez⟩ <;>
    rw [eq,ez] at m r
  · have h := armDistinct (StarWarm.reflect m)
    omega
  · have : n+2=1 := equalRoots m r
    omega
  · have : n+2=2 := equalRoots m r
    omega
  · have : 1=n+2 := equalRoots m r
    omega
  · have h := StrictSeeds.distinct hn (GuardPair.down m)
    rw [ha,hb,h]
  · have : 1=2 := equalRoots m r
    omega
  · have : 2=n+2 := equalRoots m r
    omega
  · have : 2=1 := equalRoots m r
    omega
  exact ha.trans hb.symm

theorem partnerLegal (hn : 5 ≤ n) (i : Fin 8) :
    Rest n (row (n+1) (spike n) (partner n i)) ∧
    cost (row (n+1) (spike n) (partner n i)) = 3*(n+4)+3 := by
  obtain ⟨v,no⟩ := partnerValid hn i
  have b : Big (n+1) (spike n) := StrictSeeds.valid hn 0
  refine ⟨(Inside.rest hn _ _ b v).mpr (.inr no),?_⟩
  rw [row,cost3,bSize,(Inside.markerSizes n).1,partnerSize]
  omega

theorem partnerRowDistinct (hn : 5 ≤ n)
    (m : Match (row (n+1) (spike n) (partner n i))
      (row (n+1) (spike n) (partner n j))) : i=j := by
  obtain ⟨v,no⟩ := partnerValid hn j
  have b : Big (n+1) (spike n) := StrictSeeds.valid hn 0
  rcases PairStart.compare (by omega) b v m with u|u
  · exact partnerDistinct hn u.2
  exact (no u.1).elim

theorem uniquePartner (eq : n+1 = leaves-1) (opt : Opt (3*(n+4)+3) (Rest n) (x::xs)) :
    ∃! i, Both x (row (n+1) (spike n) (partner n i)) := by
  obtain ⟨i,h⟩ := eight eq opt
  exact ⟨i,h,fun _ y => partnerRowDistinct (by unfold leaves at eq; omega)
    (TrioNext.law.trans y.2 h.1)⟩

#print axioms partnerValid
#print axioms partnerDistinct
#print axioms partnerLegal
#print axioms partnerRowDistinct
#print axioms uniquePartner
end TreeThree.AfterSpike
end
