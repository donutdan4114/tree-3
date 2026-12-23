import TreeThree.TrimBound
import Mathlib.Data.Nat.Choose.Basic

/-! The fragment made of empty, unit, sum and product is a finite
antichain of cost-zero values. Its exact endpoint uses ordinary
multiplication. The old recursion instead uses a binomial coefficient
minus one, and the discrepancy grows without bound. -/
namespace TreeThree.Trim
open Upper TreeResearch

/-- Evaluate a finite code, specifying the operation used at products. -/
inductive Size (mul : Nat → Nat → Nat) : Code → Nat → Prop where
  | empty : Size mul .empty 0
  | unit : Size mul .unit 1
  | sum {p q m k} : Size mul p m → Size mul q k → Size mul (.sum p q) (m+k)
  | prod {p q m k} : Size mul p m → Size mul q k → Size mul (.prod p q) (mul m k)

abbrev Exact := Size Nat.mul

private def Good (p : Code) (xs : List Raw) :=
  (∀ x ∈ xs, Valid p x ∧ cost x = 0) ∧ xs.Pairwise (fun x y => ¬ Emb x y)

private theorem plus {a b xs ys} (l : Good a xs) (r : Good b ys) :
    Good (.sum a b) (xs.map Raw.left ++ ys.map Raw.right) := by
  constructor
  · intro x h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨y,m,rfl⟩ := List.mem_map.mp h
      exact ⟨.left (l.1 y m).1,by rw [cost,(l.1 y m).2]⟩
    · obtain ⟨y,m,rfl⟩ := List.mem_map.mp h
      exact ⟨.right (r.1 y m).1,by rw [cost,(r.1 y m).2]⟩
  · refine List.pairwise_append.mpr ⟨l.2.map _ (fun _ _ h e => h (Emb.left_iff.mp e)),
      r.2.map _ (fun _ _ h e => h (Emb.right_iff.mp e)),?_⟩
    intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact Emb.no_lr

private def pairs (xs ys : List Raw) := xs.flatMap (fun x => ys.map (Raw.pair x))

private theorem times {a b xs ys} (l : Good a xs) (r : Good b ys) :
    Good (.prod a b) (pairs xs ys) := by
  constructor
  · intro x h
    obtain ⟨u,mu,k⟩ := List.mem_flatMap.mp h
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp k
    exact ⟨.pair (l.1 u mu).1 (r.1 v mv).1,by simp only [cost,(l.1 u mu).2,(r.1 v mv).2]⟩
  · refine List.pairwise_flatMap.mpr ⟨fun _ _ => r.2.map _
      (fun _ _ h e => h (Emb.pair_iff.mp e).2),l.2.imp ?_⟩
    intro u v no x hx y hy e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact no (Emb.pair_iff.mp e).1

private theorem count (xs ys : List Raw) : (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    rw [pairs,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
      Nat.succ_mul,Nat.add_comm]
    exact congrArg (· + ys.length) ih

private theorem enumerate {p k} (h : Exact p k) : ∃ xs, Good p xs ∧ xs.length = k := by
  induction h with
  | empty => exact ⟨[],⟨by simp,.nil⟩,rfl⟩
  | unit =>
    refine ⟨[.unit],⟨?_,by simp⟩,rfl⟩
    intro x m
    rw [List.mem_singleton] at m
    subst x
    exact ⟨.unit,by rw [cost]⟩
  | sum _ _ left right =>
    obtain ⟨xs,hx,rfl⟩ := left
    obtain ⟨ys,hy,rfl⟩ := right
    exact ⟨_,plus hx hy,by simp⟩
  | prod _ _ left right =>
    obtain ⟨xs,hx,rfl⟩ := left
    obtain ⟨ys,hy,rfl⟩ := right
    exact ⟨_,times hx hy,count xs ys⟩

theorem attained {p k} (h : Exact p k) (n : Nat) : Sequence p n k := by
  obtain ⟨xs,g,e⟩ := enumerate h
  refine ⟨xs,?_,fun _ m => (g.1 _ m).1,e⟩
  clear e
  induction xs generalizing n with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨v,pw⟩ := g
    obtain ⟨no,tail⟩ := List.pairwise_cons.mp pw
    exact ⟨by rw [(v x (.head _)).2]; omega,no,ih _ ⟨fun _ m => v _ (.tail _ m),tail⟩⟩

/-- For these codes the matching half is a singleton. The nonmatching
half contains exactly one fewer value than before. -/
theorem removeOne {p k n s} (h : Exact p k) (m : s ∈ cuts p n) :
    Exact s.2 1 ∧ ∃ l, Exact s.1 l ∧ k = l+1 := by
  induction h generalizing n s with
  | empty => rw [cuts] at m; contradiction
  | unit => rw [cuts,List.mem_singleton] at m; subst s; exact ⟨.unit,0,.empty,rfl⟩
  | sum a b left right =>
    rw [cuts] at m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨z,k,rfl⟩ := List.mem_map.mp l
      obtain ⟨g,j,t,eq⟩ := left k
      exact ⟨.sum g .empty,_,.sum t b,by omega⟩
    · obtain ⟨z,k,rfl⟩ := List.mem_map.mp r
      obtain ⟨g,j,t,eq⟩ := right k
      exact ⟨.sum .empty g,_,.sum a t,by omega⟩
  | prod a b left right =>
    rw [cuts] at m
    obtain ⟨_,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨x,mx,m⟩ := List.mem_flatMap.mp m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    obtain ⟨gx,i,u,rfl⟩ := left mx
    obtain ⟨gy,j,v,rfl⟩ := right my
    refine ⟨.prod gx gy,_,.sum (.prod u b) (.prod gx v),?_⟩
    change (i+1)*(j+1) = i*(j+1) + 1*j + 1
    rw [Nat.succ_mul,Nat.one_mul,Nat.add_assoc]

private theorem endpointLe {p k} (h : Exact p k) (n : Nat) : bound p n ≤ n+k := by
  induction k using Nat.strong_induction_on generalizing p n with
  | h k ih =>
    refine bound_le_iff.mpr ⟨by omega,?_⟩
    intro s m
    obtain ⟨_,l,h',e⟩ := removeOne h m
    exact Nat.le_trans (ih l (by omega) h' (n+1)) (by omega)

theorem sharp {p k} (h : Exact p k) (n : Nat) :
    Sequence p n k ∧ bound p n = n+k :=
  ⟨attained h n,Nat.le_antisymm (endpointLe h n) (cap (attained h n))⟩

#print axioms attained
#print axioms sharp
end TreeThree.Trim
