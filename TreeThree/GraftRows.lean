import TreeThree.GraftTag
import TreeThree.PrefixWidth

/-! Each tree after the first in a weak game controls a fresh countdown.
Every tick plays a full Pair game. No earlier tag can enter a later one
even after the leaf count resets. -/
noncomputable section
namespace TreeThree.GraftRows
open TreeResearch GlobalExchange
open ProfileTrees (E)
open QuadPhase (Trio Match Play)
open TrioMore (Pair Three pair triple)
open GoucherRuns (weak weakGrow)
open GuardTriple (gain move Barrier)
open GraftTag (tag)
open RayShape (node)
open MarkerGrowth (iterate)

variable {A T V W : Tree 1} {d k t s y x : Nat} {f : Fin d → Tree 1}
variable {p q : Trio}

def Uses (A T : Tree 1) (p : Trio) := ∃ u, Pair u ∧ p = move A T u

theorem reflects (l : Uses A V p) (r : Uses A W q) (safe : Barrier A W)
    (e : Match p q) : E V W := by
  obtain ⟨u,h,rfl⟩ := l
  obtain ⟨v,g,rfl⟩ := r
  exact (GuardTriple.reflectBarrier h g safe e).1

theorem clear (r : Uses A W q) (safe : Barrier A W) :
    ¬ Match (GuardPrefix.wrap A p) q := by
  obtain ⟨u,⟨i,h,_⟩,rfl⟩ := r
  rintro ⟨b,inj,arms⟩
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
  have e := arms j
  simp only [GuardPrefix.wrap,move,h,if_true] at e
  exact safe _ e

theorem one (safe : Barrier A T) (hy : 10 ≤ y)
    (fit : 2*A.n + T.n + 3*y + 10 ≤ t) :
    ∃ xs, Play t xs ∧ 4*gain y+6 ≤ xs.length ∧ ∀ p ∈ xs, Uses A T p := by
  obtain ⟨us,ok,a,len⟩ := (TrioMore.pairSpec (3*y+7)).1
  refine ⟨us.map (move A T),GuardTriple.playBarrier ok a safe (by omega),?_,?_⟩
  · rw [List.length_map,len]
    exact GuardTriple.funded hy
  intro p m
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
  exact ⟨u,a u h,rfl⟩

theorem countdown (a : E A (node f)) (eq : A.n = (node f).n) (big : 2 ≤ A.n)
    (avoid : ¬ E A V) (hy : 10 ≤ y) (fit : 3*A.n + V.n + k + 3*y + 10 ≤ t) :
    ∃ xs, Play t xs ∧ 4*iterate gain (k+1) y+6 ≤ xs.length ∧
      ∀ p ∈ xs, ∃ j ≤ k, Uses A (tag f V j) p := by
  induction k generalizing t y with
  | zero =>
    obtain ⟨xs,ok,low,seen⟩ := one (T:=tag f V 0) (t:=t)
      (GraftTag.barrier avoid big eq) hy (by rw [GraftTag.size]; omega)
    exact ⟨xs,ok,low,fun p m => ⟨0,le_rfl,seen p m⟩⟩
  | succ k ih =>
    obtain ⟨xs,ok,low,seen⟩ := one (T:=tag f V (k+1)) (t:=t)
      (GraftTag.barrier avoid big eq) hy (by rw [GraftTag.size]; omega)
    obtain ⟨ys,after,out,uses⟩ := ih (y:=gain y) (t:=t+xs.length)
      (by have := GuardTriple.ample hy; omega) (by omega)
    refine ⟨xs++ys,DecimalExchange.join ok after ?_,?_,?_⟩
    · intro p m q n e
      obtain ⟨j,hj,u⟩ := uses q n
      have h := reflects (seen p m) u (GraftTag.barrier avoid big eq) e
      have := (GraftTag.order a avoid big eq h).1
      omega
    · rw [iterate,List.length_append]
      exact out.trans (Nat.le_add_left _ _)
    intro p m
    rcases List.mem_append.mp m with l|r
    · exact ⟨k+1,le_rfl,seen p l⟩
    obtain ⟨j,hj,u⟩ := uses p r
    exact ⟨j,by omega,u⟩

def jump (n : Nat) := iterate gain n n

theorem grows (y : Nat) : y ≤ jump y := PrefixWidth.more _ le_rfl

theorem resets {vs : List (Tree 1)} (a : E A (node f)) (eq : A.n = (node f).n)
    (big : 2 ≤ A.n) (leg : TreeLegal s vs) (avoid : ∀ V ∈ vs, ¬ E A V)
    (pos : 0 < vs.length) (hy : 10 ≤ y) (fit : 3*A.n + s + 4*y + 9 ≤ t) :
    ∃ xs, Play t xs ∧ 4*iterate jump vs.length y+6 ≤ xs.length ∧
      ∀ p ∈ xs, ∃ V ∈ vs, ∃ j, Uses A (tag f V j) p := by
  induction vs generalizing s y t with
  | nil => contradiction
  | cons V vs ih =>
    obtain ⟨xs,ok,low,seen⟩ := countdown (V:=V) (t:=t) (k:=y-1)
      a eq big (avoid V List.mem_cons_self) hy (by have := leg.1; omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ y)] at low
    change 4*jump y+6 ≤ xs.length at low
    rw [List.length_cons,iterate]
    have small : ∀ W ∈ vs, ¬ E A W := fun W m => avoid W (List.mem_cons_of_mem _ m)
    have front (p) (m : p ∈ xs) : ∃ W ∈ V::vs, ∃ j, Uses A (tag f W j) p := by
      obtain ⟨j,_,h⟩ := seen p m
      exact ⟨V,List.mem_cons_self,j,h⟩
    by_cases left : 0 < vs.length
    · obtain ⟨ys,after,out,uses⟩ := ih leg.2.2 small left (hy.trans (grows _))
        (t:=t+xs.length) (by omega)
      refine ⟨xs++ys,DecimalExchange.join ok after ?_,?_,?_⟩
      · intro p m q n e
        obtain ⟨_,_,u⟩ := seen p m
        obtain ⟨W,h,_,v⟩ := uses q n
        have sub := reflects u v (GraftTag.barrier (small W h) big eq) e
        exact leg.2.1 W h (GraftTag.order a (small W h) big eq sub).2
      · rw [List.length_append]
        exact out.trans (Nat.le_add_left _ _)
      intro p m
      rcases List.mem_append.mp m with l|r
      · exact front _ l
      obtain ⟨W,h,u⟩ := uses p r
      exact ⟨W,List.mem_cons_of_mem _ h,u⟩
    rw [show vs.length = 0 by omega,iterate]
    exact ⟨xs,ok,low,front⟩

theorem startLe (n y : Nat) : y ≤ iterate jump n y := by
  induction n generalizing y with
  | zero => exact le_rfl
  | succ n ih => exact (grows _).trans (ih _)

/-- An arbitrary legal preliminary play, followed by a countdown per
noninitial tag, followed by all the original rows. -/
theorem bound {us : List Trio} (ok : Play s us) (hx : 1 ≤ x) (hy : 10 ≤ y)
    (fit : 3*x+6+s ≤ t) (paid : 4*(x+1)+4*y+10 ≤ t+us.length) :
    4*iterate gain (weak x) (iterate jump (weak x-1) y)+6 ≤ triple t := by
  obtain ⟨vs,leg,_,len⟩ := (peakSpec (x+1) (fun _ : Tree 1 => True)).1
  change vs.length = weak x at len
  have long := weakGrow x
  cases vs with
  | nil => rw [List.length_nil] at len; omega
  | cons A vs =>
    have full : A.n = x+1 := by
      have b := leg.1
      by_contra ne
      have e := GuardPrefix.extend leg (t:=x+1) (by omega) le_rfl
      have c := (peakSpec (x+1) (fun _ : Tree 1 => True)).2 _ e (fun _ _ => trivial)
      change (RayShape.up A :: A :: vs).length ≤ weak x at c
      rw [List.length_cons,len] at c
      omega
    have big : 2 ≤ A.n := by omega
    have safe : ∀ T ∈ A::vs, GuardPair.Safe A T := by
      intro T m
      rcases List.mem_cons.mp m with rfl|u
      · exact Or.inl rfl
      exact Or.inr (leg.2.1 _ u)
    obtain ⟨d,f,a,_,eq⟩ := RayShape.split A
    have tail : vs.length = weak x-1 := by rw [List.length_cons] at len; omega
    let front := us.map (GuardPrefix.wrap A)
    have count : front.length = us.length := List.length_map _
    have pre : Play t front := GuardPrefix.pack ok (by omega)
    obtain ⟨xs,mid,low,seen⟩ := resets (t:=t+front.length) a eq big leg.2.2 leg.2.1
      (by omega) hy (by omega)
    have both : Play t (front++xs) := by
      apply DecimalExchange.join pre mid
      intro p m q n
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      obtain ⟨V,h,_,u⟩ := seen _ n
      exact clear u (GraftTag.barrier (leg.2.1 V h) big eq)
    obtain ⟨ys,after,out,used⟩ := GuardTriple.blocks
      (t:=t+(front++xs).length) leg safe (by rw [len]; omega)
      (hy.trans (startLe vs.length y)) (by rw [List.length_append]; omega)
    have all : Play t ((front++xs)++ys) := by
      apply DecimalExchange.join both after
      intro p m q n e
      obtain ⟨W,h,v,c,rfl⟩ := used _ n
      rcases List.mem_append.mp m with l|r
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
        exact GuardPrefix.separate (safe _ h) c e
      obtain ⟨V,_,j,u⟩ := seen _ r
      exact GraftTag.last a eq (safe _ h) (reflects u ⟨v,c,rfl⟩
        (fun _ => GuardPair.reject (safe _ h)) e)
    have allow : ∀ p ∈ (front++xs)++ys, Three p := by
      intro p m
      rcases List.mem_append.mp m with l|r
      · rcases List.mem_append.mp l with pre|row
        · obtain ⟨z,_,rfl⟩ := List.mem_map.mp pre
          exact fun i => GuardPair.forkBig A (z i)
        obtain ⟨_,_,_,_,_,rfl⟩ := seen _ row
        exact GuardTriple.allow _ _ _
      obtain ⟨_,_,_,_,rfl⟩ := used _ r
      exact GuardTriple.allow _ _ _
    rw [len,tail] at out
    exact out.trans ((show ys.length ≤ ((front++xs)++ys).length by
      rw [List.length_append]; omega).trans ((TrioMore.tripleSpec t).2 _ all allow))

def rounds := weak GuardPrefix.index - 1
def length := iterate gain (weak GuardPrefix.index) (iterate jump rounds 10)

theorem actual : 4*length+6 ≤ triple Trio.initial := by
  obtain ⟨us,ok,len⟩ := GuardPrefix.seed
  exact bound (x:=GuardPrefix.index) (y:=10) ok (by decide) le_rfl (by decide)
    (by rw [List.length_cons,len,WeakExact.value]; decide)

#print axioms countdown
#print axioms resets
#print axioms bound
#print axioms actual
end TreeThree.GraftRows
end
