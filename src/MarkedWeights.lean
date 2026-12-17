import MarkedFrame

/-! Capacity inequalities for a native injective assignment of unordered
branches. Equality of the total capacities forces equality in every occupied
branch, even when the two sibling lists have different cardinalities. -/
namespace MarkedWeights
private theorem sumCat (a b : List Nat) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih,Nat.add_assoc]

theorem eraseSum [DecidableEq α] (w : α → Nat) {x : α} {xs : List α} (hx : x∈xs) :
    ((xs.erase x).map w).sum+w x=(xs.map w).sum := by
  obtain ⟨a,b,_,xsEq,er⟩ := List.exists_erase_eq hx
  rw [er,xsEq]; simp only [List.map_append,List.map_cons,sumCat,List.sum_cons]; omega

theorem subsetSum [DecidableEq α] (w : α → Nat) {xs ys : List α}
    (nd : xs.Nodup) (sub : ∀x∈xs,x∈ys) : (xs.map w).sum≤(ys.map w).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have split := eraseSum w (sub x (by simp))
    have tails := ih (ys:=ys.erase x) nd (by
      intro y hy; have neq : y≠x := fun eq => fresh (eq ▸ hy)
      apply (List.mem_erase_of_ne neq).mpr
      exact sub _ (List.mem_cons_of_mem x hy))
    simp only [List.map_cons,List.sum_cons]; omega

theorem sumMap {xs : List α} {a b : α → Nat} (h : ∀x∈xs,a x≤b x) :
    (xs.map a).sum≤(xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have head := h x (by simp)
    simp only [List.map_cons,List.sum_cons]; omega

theorem sumMapStrict {xs : List α} {a b : α → Nat} (h : ∀x∈xs,a x≤b x)
    {i : α} (hi : i∈xs) (lt : a i<b i) : (xs.map a).sum<(xs.map b).sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have rest := sumMap (xs:=xs) (fun y hy => h y (List.mem_cons_of_mem x hy))
    have head := h x (by simp)
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with rfl|hin
    · omega
    · have strict := ih (fun y hy => h y (List.mem_cons_of_mem x hy)) hin
      omega

abbrev total (f : Fin n → Nat) := ((List.finRange n).map f).sum

theorem inRange (i : Fin n) : i∈List.finRange n := by
  rw [List.finRange,List.mem_ofFn]; exact ⟨i,rfl⟩

theorem mapBound {a : Fin n → Nat} {b : Fin m → Nat} {f : Fin n → Fin m}
    (inj : ∀i j, f i=f j → i=j) (le : ∀ i, a i≤b (f i)) : total a≤total b := by
  have nd : ((List.finRange n).map f).Nodup :=
    List.Pairwise.map f (fun i j ne eq => ne (inj i j eq)) (NativeChildren.finNodup n)
  have sub := subsetSum (ys:=List.finRange m) b nd (fun i _ => inRange i)
  have first := sumMap (xs:=List.finRange n) (fun i _ => le i)
  rw [List.map_map] at sub
  exact Nat.le_trans first sub

theorem tight {a : Fin n → Nat} {b : Fin m → Nat} {f : Fin n → Fin m}
    (inj : ∀i j, f i=f j → i=j) (le : ∀ i, a i≤b (f i)) (eq : total a=total b) (i : Fin n) :
    a i=b (f i) := by
  apply Nat.le_antisymm (le i); apply Nat.le_of_not_gt; intro lt
  have strict := sumMapStrict (xs:=List.finRange n) (fun i _ => le i) (inRange i) lt
  have nd : ((List.finRange n).map f).Nodup :=
    List.Pairwise.map f (fun i j ne eq => ne (inj i j eq)) (NativeChildren.finNodup n)
  have sub := subsetSum (ys:=List.finRange m) b nd (fun j _ => inRange j)
  rw [List.map_map] at sub
  exact Nat.not_lt_of_ge (Nat.le_of_eq eq.symm) (Nat.lt_of_lt_of_le strict sub)

theorem totalGet (a : List α) (w : α → Nat) : total (fun i => w (a.get i))=(a.map w).sum := by
  apply congrArg List.sum; apply List.ext_getElem
  · simp
  · intro i hi hj; simp

end MarkedWeights
