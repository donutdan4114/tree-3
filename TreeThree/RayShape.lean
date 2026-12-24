import TreeThree.RayPrune

/-! Rigidity for the moving-root embedding relation. Every intermediate
vertex rank, from 3 through n-2 inclusive, has at least two different
shapes unless the tree is a path or a star. -/
noncomputable section
namespace TreeThree.RayShape
open TreeResearch
open ProfileTrees (E)
variable {k : Nat} {T : Tree 1}

theorem UniqueAt.down (h : UniqueAt (up T) (k+1)) : UniqueAt T k := by
  intro A B a b x y
  have e := h _ _ (by rw [upSize,a]; omega) (by rw [upSize,b]; omega) (extend x) (extend y)
  obtain ⟨_,_,sub⟩ := atRoot e (by simp [total,a,b])
  exact sub 0

theorem noUnaryStar (h : 3 ≤ k) (big : k+1 ≤ T.n) (u : UniqueAt (up T) (k+1))
    (a : E T (bush (T.n-1))) : False := by
  obtain ⟨A,s,x⟩ := TrioNext.trim T (by omega : 1 ≤ k) (by omega)
  have rev := TrioNext.reverse a (by rw [bushSize]; omega)
  have b : E (bush k) T :=
    ProfileTrees.law.trans (anyBush _ (by omega : k ≤ T.n-1)) rev
  have v := u _ _ (by rw [bushSize]; omega) (by rw [upSize,s]; omega)
    (ProfileTrees.law.trans b (upIn _)) (extend x)
  have : k ≤ 1 := arity v (by simp [total,s])
  omega

theorem rigid {T : Tree 1} {k : Nat} (h : 3 ≤ k) (big : k+2 ≤ T.n)
    (unique : ∀ A B : Tree 1, A.n = k → B.n = k → E A T → E B T → E A B) :
    ∃ kind, E T (ray kind T.n) := by
  induction k,h using Nat.le_induction generalizing T with
  | base =>
    by_cases e : E (chain 2) T
    · exact ⟨true,pathOf (fun f => banFork 2 (unique _ _ (bushSize 2) (chainSize 2) f e))⟩
    exact ⟨false,starOf e⟩
  | succ k lo ih =>
    obtain ⟨d,f,v,w,s⟩ := split T
    have u : UniqueAt (node f) (k+1) := UniqueAt.restrict unique w
    match d with
    | 0 => simp [total] at s; omega
    | 1 =>
      rw [degOne] at v s u
      rw [upSize] at s
      obtain ⟨q,a⟩ := ih (T:=f 0) (by omega) u.down
      cases q
      · exact (noUnaryStar lo (by omega) u a).elim
      refine ⟨true,ProfileTrees.law.trans v ?_⟩
      change E (up (f 0)) (chain (T.n-1))
      rw [show T.n-1=(f 0).n-1+1 by omega,chain]
      exact extend a
    | n+2 =>
      obtain ⟨e,a⟩ := tiny f (branching (by omega) (by omega) (by omega) u)
      refine ⟨false,ProfileTrees.law.trans v ?_⟩
      change E (node f) (bush (T.n-1))
      rw [show T.n-1=n+2 by omega]
      exact e

theorem criterion (h : 3 ≤ k) (big : k+2 ≤ T.n) :
    UniqueAt T k ↔ ∃ kind, E T (ray kind T.n) := by
  refine ⟨rigid h big,?_⟩
  rintro ⟨q,a⟩ A B x y e f
  have b := below (ProfileTrees.law.trans e a)
  have c := below (ProfileTrees.law.trans f a)
  rw [x] at b
  rw [y] at c
  exact ProfileTrees.law.trans b (TrioNext.reverse c (y.trans (size q (by omega)).symm))

#print axioms rigid
#print axioms criterion
end TreeThree.RayShape
end
