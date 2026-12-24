import TreeThree.FullSize
import TreeThree.MixOrder
import TreeThree.StarSpare
import TreeThree.StarWarm
import TreeThree.OpeningSix

/-! Only one of the three one-vertex growths of a star needs one more
child. Both other choices fit in a common tree of height three. -/
noncomputable section
namespace TreeThree.StarChoice
open TreeResearch
open ProfileTrees (E)
open RayShape (bush up tip node)
open FullCode (full)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three triple)
open TrioNext (Opt)
open StarWarm (leaves)
variable {d : Nat} {T I J : Tree 1} {x y : Trio} {xs : List Trio}

theorem extension (big : 2 ≤ d) (a : E (bush d) T) (sz : T.n = (bush d).n+1) :
    E T (full d 2) ∨ E T (bush (d+1)) := by
  obtain ⟨k,f,l,r,s⟩ := RayShape.split T
  rcases RayShape.project (ProfileTrees.law.trans a l) with ⟨p,inj,_⟩|⟨i,sub⟩
  · have le : d ≤ k := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    rcases le.eq_or_lt with h|h
    · subst k
      left
      apply ProfileTrees.law.trans l
      rw [show 2 = 1+1 by rfl, full]
      apply RayShape.align id Function.injective_id
      intro j
      have small : (f j).n ≤ 2 := by
        have bound : ∑ i : Fin d, (1 + if i=j then (f j).n-1 else 0) ≤ ∑ i, (f i).n := by
          apply Finset.sum_le_sum
          intro i _
          have := (f i).nonempty
          by_cases eq : i=j
          · subst i; simp; omega
          simp [eq]; omega
        simp [Finset.sum_add_distrib] at bound
        rw [RayShape.total] at s
        rw [RayShape.bushSize] at sz
        omega
      have e : E (f j) (RayShape.chain 1) := by
        by_cases q : 2 ≤ (f j).n
        · exact TrioNext.reverse (RayShape.edge q) (by rw [RayShape.chainSize]; omega)
        have := (f j).nonempty
        exact ProfileTrees.law.trans (RayShape.one (by omega)) (RayShape.tipIn _)
      apply ProfileTrees.law.trans e
      exact RayShape.anyBush (fun _ : Fin d => tip) (show 1 ≤ d by omega)
    right
    exact TrioNext.reverse (ProfileTrees.law.trans (RayShape.anyBush f h) r)
      (by rw [sz,RayShape.bushSize,RayShape.bushSize]; omega)
  left
  have high : E (up (bush d)) T :=
    ProfileTrees.law.trans (RayShape.align (fun _ => i)
      (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => sub)) r
  apply ProfileTrees.law.trans (TrioNext.reverse high (by rw [RayShape.upSize,sz,Nat.add_comm]))
  rw [show 2 = 1+1 by rfl,full]
  exact RayShape.align (fun _ => ⟨0,by omega⟩)
    (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => ProfileTrees.law.refl _)

def candidate : Trio := OpeningSix.stars (leaves+1) leaves

theorem candidateCost : cost candidate = Trio.initial :=
  OpeningSix.starsCost.trans (by decide)

def Exclusion (x : Trio) := ∀ I J, E I (full leaves 2) →
  E J (full leaves 2) ∨ E J (bush (leaves+1)) → Match x ![bush leaves,I,J] → False

theorem choose (opt : Opt Trio.initial Three (x::xs))
    (high : StarSpare.High (bush leaves) x) (exclude : Exclusion x) :
    MixOrder.Both x candidate := by
  obtain ⟨ws,warm,allowed,long,good⟩ := StarWarm.actual
  have e : Trio.initial = 3*(bush leaves).n+2 := by rw [RayShape.bushSize]; decide
  have big : 2 ≤ leaves := by decide
  have ha : 3 ≤ (bush leaves).n := by rw [RayShape.bushSize]; omega
  have room : 3*(bush leaves).n+4 ≤ ws.length := by
    have l := Nat.lt_two_pow_self (n:=1000*Trio.initial)
    omega
  obtain ⟨I,J,⟨ei,si⟩,⟨ej,sj⟩,a,b⟩ := StarSpare.split ha e warm allowed room
    (fun y m => ⟨(good y m).1,(good y m).2.1⟩) opt high
  have q := extension big ej sj
  rcases extension big ei si with h|h
  · exact (exclude _ _ h q a).elim
  rcases q with l|l
  · exact (exclude _ _ l (.inr h) (TrioNext.law.trans a
      (MixOrder.either (ProfileTrees.law.refl _) (.inr
        ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩)))).elim
  have perm : Match ![bush leaves,I,J] candidate := by
    refine ⟨![2,0,1],by decide,?_⟩
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact ProfileTrees.law.refl (bush leaves)
    · exact h
    exact l
  have eq : cost x = cost candidate := by
    have u := TrioNext.mono a
    have v := TrioNext.mono b
    have price : cost ![bush leaves,I,J] = (bush leaves).n + I.n + J.n := rfl
    rw [candidateCost]
    omega
  exact ⟨TrioNext.law.trans a perm,TagTail.reverseMatch (TrioNext.law.trans a perm) eq⟩


def Omitted (xs : List Trio) (y : Trio) :=
  Three y ∧ cost y = Trio.initial+1 ∧ ¬ Profile.Present Match xs y

theorem layer (opt : Opt Trio.initial Three (x::xs)) (head : MixOrder.Both x candidate)
    (p : Three y) (n : cost y = Trio.initial+1) :
    Match candidate y ↔ ¬ Profile.Present Match (x::xs) y := by
  rw [←TagPeak.first opt p n]
  exact ⟨TrioNext.law.trans head.1,TrioNext.law.trans head.2⟩

theorem six (opt : Opt Trio.initial Three (x::xs)) (head : MixOrder.Both x candidate) :
    ∃ F, TagTail.Catalog (Omitted (x::xs)) F ∧ F.card = 6 := by
  have big : 2 ≤ leaves := by decide
  obtain ⟨F,f,w⟩ := OpeningSix.upper (a:=leaves+1) (by omega) big
  have p : Three candidate := OpeningSix.starsThree (by omega) big
  have z : OpeningSix.Front candidate F := f
  refine ⟨F,?_,le_antisymm w (OpeningSix.actual.1 _ _ p candidateCost z)⟩
  intro r
  rw [z]
  constructor
  · rintro ⟨y,⟨a,m,n⟩,eq⟩
    rw [candidateCost] at n
    exact ⟨y,⟨a,n,(layer opt head a n).mp m⟩,eq⟩
  rintro ⟨y,⟨a,n,m⟩,eq⟩
  exact ⟨y,⟨a,(layer opt head a n).mpr m,by rw [n,candidateCost]⟩,eq⟩

#print axioms extension
#print axioms choose
#print axioms six
end TreeThree.StarChoice
end
