import TreeThree.GraftRows

/-! A replay with a linear size allowance for coding one arm. The other
two arms are protected by a common fork. Decreasing the number of unary
parents above the forks pays for the linear factor on subsequent moves. -/
noncomputable section
namespace TreeThree.ArmReplay
open TreeResearch
open RayShape (up upIn upSize)
open GuardPair (fork forkSize forkBig cancel dive)
open ProfileTrees (E)
open QuadPhase (Trio Match cost Play)

variable {A T U : Tree 1} {j k s t C : Nat} {x y : Trio} {xs : List Trio}
variable {c : Tree 1 → Tree 1} {P : Tree 1 → Prop} {i l : Fin 3}

def stem (T : Tree 1) : Nat → Tree 1
  | 0 => T
  | j+1 => up (stem T j)

theorem stemSize (T j) : (stem T j).n = T.n+j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [stem,upSize,ih]; omega

theorem stemIn (T j) : E T (stem T j) := by
  induction j with
  | zero => exact ProfileTrees.law.refl _
  | succ j ih => exact ProfileTrees.law.trans ih (upIn _)

theorem stemCancel (h : E (stem (fork A T) j) (stem (fork A U) k)) : E T U := by
  have e := ProfileTrees.law.trans (stemIn _ _) h
  clear h
  induction k with
  | zero => exact cancel e
  | succ k ih => exact ih (dive e)

def copy (A : Tree 1) (c : Tree 1 → Tree 1) (x : Trio) (i : Fin 3) (j : Nat) : Trio :=
  fun l => if l=i then c (x l) else stem (fork A (x l)) j

theorem price (A c x i j) : cost (copy A c x i j) + (x i).n =
    cost x + (c (x i)).n + 2*j + 2*A.n + 2 := by
  rcases (by decide : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2) i with rfl|rfl|rfl <;>
    simp [cost,copy,stemSize,forkSize] <;> omega

theorem allow (h : 3 ≤ (c (x i)).n) : TrioMore.Three (copy A c x i j) := by
  intro l
  unfold copy
  split
  · rename_i eq
    exact eq.symm ▸ h
  rw [stemSize]
  exact (forkBig _ _).trans (Nat.le_add_right _ _)

theorem reflect (hx : P (x i)) (hy : P (y l)) (miss : ¬ E A (c (y l)))
    (back : ∀ U V, P U → P V → E (c U) (c V) → E U V)
    (h : Match (copy A c x i j) (copy A c y l k)) : Match x y := by
  obtain ⟨f,inj,sub⟩ := h
  have align : f i = l := by
    obtain ⟨a,rfl⟩ := Finite.surjective_of_injective inj l
    by_contra ne
    have diff : a ≠ i := fun eq => ne (congrArg f eq.symm)
    have e := sub a
    simp only [copy,if_neg diff,if_true] at e
    exact miss (ProfileTrees.law.trans (GuardPair.left A _) (ProfileTrees.law.trans (stemIn _ _) e))
  refine ⟨f,inj,?_⟩
  intro a
  have e := sub a
  by_cases hi : a=i
  · subst a
    rw [align]
    simp only [copy,align,if_true] at e
    exact back _ _ hx hy e
  have diff : f a ≠ l := fun eq => hi (inj (eq.trans align.symm))
  simp only [copy,if_neg hi,if_neg diff] at e
  exact stemCancel e

def block (A : Tree 1) (c : Tree 1 → Tree 1) (x : Trio) (i : Fin 3) : Nat → List Trio
  | 0 => []
  | j+1 => copy A c x i j :: block A c x i j

theorem length (A c x i k) : (block A c x i k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [block,List.length_cons,ih]

theorem member (h : y ∈ block A c x i k) : ∃ j < k, y = copy A c x i j := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    rw [block,List.mem_cons] at h
    rcases h with e|m
    · exact ⟨k,by omega,e⟩
    obtain ⟨j,f,g⟩ := ih m
    exact ⟨j,by omega,g⟩

theorem play (pos : 0 < C) (cap : cost x ≤ s) (small : (c (x i)).n ≤ C*(x i).n)
    (fit : C*s+2*C+2*A.n+2 ≤ t) (le : k ≤ C) : Play t (block A c x i k) := by
  induction k generalizing t with
  | zero => trivial
  | succ k ih =>
    rw [block]
    refine ⟨?_,?_,ih (by omega) (by omega)⟩
    · have sum := price A c x i k
      have sub : (x i).n ≤ cost x := by
        unfold cost
        rcases (by decide : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2) i with rfl|rfl|rfl <;> omega
      obtain ⟨r,rs⟩ := Nat.exists_eq_add_of_le (sub.trans cap)
      have loose : r ≤ C*r := Nat.le_mul_of_pos_left _ pos
      rw [rs,Nat.mul_add] at fit
      omega
    intro y m h
    obtain ⟨j,lt,rfl⟩ := member m
    have mono := TrioNext.mono h
    have := price A c x i k
    have := price A c x i j
    omega

theorem encode (pos : 0 < C) (ok : Play s xs) (has : ∀ x ∈ xs, ∃ i, P (x i))
    (spec : ∀ T, P T → 3 ≤ (c T).n ∧ (c T).n ≤ C*T.n ∧ ¬ E A (c T))
    (back : ∀ U V, P U → P V → E (c U) (c V) → E U V)
    (fit : C*s+2*C+2*A.n+2 ≤ t) :
    ∃ ys, Play t ys ∧ ys.length = C*xs.length ∧
      ∀ y ∈ ys, ∃ x ∈ xs, ∃ i, P (x i) ∧ ∃ j, y = copy A c x i j := by
  induction xs generalizing s t with
  | nil => exact ⟨[],trivial,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨i,hi⟩ := has x List.mem_cons_self
    have first := play pos ok.1 (spec _ hi).2.1 fit le_rfl
    obtain ⟨ys,after,len,seen⟩ := ih (t:=t+(block A c x i C).length) ok.2.2
      (fun u h => has u (List.mem_cons_of_mem _ h)) (by rw [length,Nat.mul_succ]; omega)
    refine ⟨_,DecimalExchange.join first after ?_,?_,?_⟩
    · intro a m b n e
      obtain ⟨j,_,rfl⟩ := member m
      obtain ⟨y,l,u,h,k,rfl⟩ := seen _ n
      exact ok.2.1 y l (reflect hi h (spec _ h).2.2 back e)
    · rw [List.length_append,length,len,List.length_cons,Nat.mul_succ,Nat.add_comm]
    intro y m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨j,_,h⟩ := member l
      exact ⟨x,List.mem_cons_self,i,hi,j,h⟩
    obtain ⟨u,h,w⟩ := seen _ r
    exact ⟨u,List.mem_cons_of_mem _ h,w⟩

/-- Any arm code satisfying the stated size and embedding conditions
gives a Three replay, with a protected arm in each move. -/
theorem replay {s t C : Nat} {A : Tree 1} {c : Tree 1 → Tree 1} {P : Tree 1 → Prop}
    {xs : List Trio} (pos : 0 < C) (ok : Play s xs) (has : ∀ x ∈ xs, ∃ i, P (x i))
    (spec : ∀ T, P T → 3 ≤ (c T).n ∧ (c T).n ≤ C*T.n ∧ ¬ E A (c T))
    (back : ∀ U V, P U → P V → E (c U) (c V) → E U V)
    (fit : C*s+2*C+2*A.n+2 ≤ t) :
    ∃ ys, Play t ys ∧ (∀ y ∈ ys, TrioMore.Three y) ∧ ys.length = C*xs.length ∧
      ∀ y ∈ ys, ∃ i, ¬ E A (y i) := by
  obtain ⟨ys,leg,len,seen⟩ := encode pos ok has spec back fit
  refine ⟨ys,leg,?_,len,?_⟩
  · intro y m
    obtain ⟨x,_,i,h,j,rfl⟩ := seen y m
    exact allow (spec _ h).1
  intro y m
  obtain ⟨x,_,i,h,j,rfl⟩ := seen y m
  exact ⟨i,by simpa only [copy,if_true] using (spec _ h).2.2⟩

#print axioms reflect
#print axioms play
#print axioms encode
#print axioms replay
end TreeThree.ArmReplay
end
