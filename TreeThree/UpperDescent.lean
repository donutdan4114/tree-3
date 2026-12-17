import TreeThree.UpperParts
import TreeThree.UpperTree

/-! Each affordable forbidden value admits one common residual expression
for its entire avoiding class. The code family R and all cost budgets
are independent of the individual survivors in that class. -/
namespace TreeThree.Upper

private theorem assemble {p : Code} {xs : List Raw} {n : Nat} (f : Raw → Nat)
    (pos : ∀ x ∈ xs, 1 ≤ f x) (weigh : ∀ x ∈ xs, cost x ≤ f x)
    (cheap : (xs.map f).sum ≤ n)
    (step : ∀ x ∈ xs, cost x ≤ n → ∃ q ∈ R p n, Covers p q x) :
    ∃ vs, Across (fun x q => Covers p q x) xs vs ∧ vs.length ≤ n ∧
      ∀ v ∈ vs, v ∈ R p n := by
  have many : xs.length ≤ (xs.map f).sum := by
    clear step cheap weigh
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      have ht := ih (fun y hy => pos y (List.mem_cons_of_mem _ hy))
      have hx := pos x (by simp)
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  have result : ∃ vs, Across (fun x q => Covers p q x) xs vs ∧ ∀ v ∈ vs, v ∈ R p n := by
    clear many
    induction xs with
    | nil => exact ⟨[],.nil,by simp⟩
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons] at cheap
      have := weigh x (by simp)
      obtain ⟨q,mem,h⟩ := step x (by simp) (by omega)
      obtain ⟨vs,covered,all⟩ := ih (fun y hy => pos y (List.mem_cons_of_mem _ hy))
        (fun y hy => weigh y (List.mem_cons_of_mem _ hy)) (by omega)
        (fun y hy => step y (List.mem_cons_of_mem _ hy))
      exact ⟨q::vs,.cons h covered,List.forall_mem_cons.mpr ⟨mem,all⟩⟩
  obtain ⟨vs,covered,all⟩ := result
  exact ⟨vs,covered,by rw [←covered.len]; omega,all⟩

theorem descent {p : Code} {x : Raw} {n : Nat} (valid : Valid p x) (cheap : cost x ≤ n) :
    ∃ q ∈ R p n, Covers p q x := by
  induction valid generalizing n with
  | unit => exact ⟨_,mem_unit n,.unit⟩
  | left _ ih =>
    rw [cost] at cheap
    obtain ⟨c,m,h⟩ := ih cheap
    exact ⟨_,mem_sumLeft m,.sumLeft h⟩
  | right _ ih =>
    rw [cost] at cheap
    obtain ⟨c,m,h⟩ := ih cheap
    exact ⟨_,mem_sumRight m,.sumRight h⟩
  | pair _ _ left right =>
    rw [cost] at cheap
    obtain ⟨c,mc,hc⟩ := left (n:=n) (by omega)
    obtain ⟨d,md,hd⟩ := right (n:=n) (by omega)
    exact ⟨_,mem_prod mc md,.prod hc hd⟩
  | @bag a xs _ ih =>
    rw [cost] at cheap
    obtain ⟨vs,h,len,all⟩ := assemble (p:=a) (fun x => max 1 (cost x))
      (fun _ _ => Nat.le_max_left _ _) (fun _ _ => Nat.le_max_right _ _) cheap
      (fun y hy => ih y hy)
    exact ⟨_,mem_bag len all,.bag h⟩
  | @node a slots t x xs arity label all root children =>
    rw [cost] at cheap
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨c,mc,hc⟩ := root (n:=n) (by omega)
      obtain ⟨vs,h,len,each⟩ := assemble (p:=.tree a slots) (xs:=xs) (n:=n) cost
        (fun z hz => (all z hz).tree_pos) (fun _ _ => Nat.le_refl _) (by omega)
        (fun z hz => children z hz)
      have non : rootType a slots t ≠ .empty := by
        intro e; rw [e] at label; cases label
      obtain ⟨b,ys,mem,chg⟩ := treeChoice non (by rwa [←h.len]) mc len each
      exact ⟨_,mem,.tree chg hc h⟩

#print axioms descent

end TreeThree.Upper

