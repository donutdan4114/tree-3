import Std

namespace MinimalBad
variable {α : Type}
def Bad (R : α → α → Prop) (f : Nat → α) := ∀ i j, i<j → ¬R (f i) (f j)
def Good (R : α → α → Prop) := ∀ f, ¬Bad R f
def Agree (n : Nat) (f g : Nat → α) := ∀ i, i<n → f i=g i

theorem minimum {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n≤m := by
  obtain ⟨n,h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ m, m<n ∧ P m
    · obtain ⟨m,lt,ok⟩ := small
      exact ih m lt ok
    · exact ⟨n,h,fun m hm => by
        by_cases lt : m<n
        · exact False.elim (small ⟨m,lt,hm⟩)
        · omega⟩

private theorem stepExists {R : α → α → Prop} (rank : α → Nat)
    (g : {f // Bad R f}) (n : Nat) :
    ∃ next : {f // Bad R f}, Agree n next.val g.val ∧
      ∀ h, Bad R h → Agree n h g.val → rank (next.val n)≤rank (h n) := by
  let P (k : Nat) := ∃ h, Bad R h ∧ Agree n h g.val ∧ rank (h n)=k
  obtain ⟨k,⟨h,bad,agree,eq⟩,lowest⟩ := minimum (P:=P)
    ⟨rank (g.val n),g.val,g.property,fun _ _ => rfl,rfl⟩
  exact ⟨⟨h,bad⟩,agree,fun f hf ha => eq ▸ lowest _ ⟨f,hf,ha,rfl⟩⟩

theorem minimal {R : α → α → Prop} (rank : α → Nat) (start : ∃ f, Bad R f) :
    ∃ f, Bad R f ∧ ∀ n h, Bad R h → Agree n h f → rank (f n)≤rank (h n) := by
  classical
  let stage : Nat → {f // Bad R f} :=
    Nat.rec ⟨start.choose,start.choose_spec⟩ (fun n g => (stepExists rank g n).choose)
  have rule (n : Nat) := (stepExists rank (stage n) n).choose_spec
  let f (i : Nat) := (stage (i+1)).val i
  have locked (n : Nat) : Agree n (stage n).val f := by
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      by_cases e : i=n
      · subst i; rfl
      · have lt : i<n := by omega
        exact ((rule n).1 i lt).trans (ih i lt)
  refine ⟨f,?_,?_⟩
  · intro i j lt
    rw [←locked (j+1) i (by omega),←locked (j+1) j (by omega)]
    exact (stage (j+1)).property i j lt
  · intro n h hb ha
    exact (rule n).2 h hb (fun i hi => (ha i hi).trans (locked n i hi).symm)

def Under (child : α → α → Prop) (f : Nat → α) := {x : α // ∃ n, child x (f n)}

/-- A tail starting at the smallest parent index suffices in the usual splice proof. -/
theorem smallGood {R child : α → α → Prop} {rank : α → Nat} {f : Nat → α}
    (bad : Bad R f)
    (least : ∀ n h, Bad R h → Agree n h f → rank (f n)≤rank (h n))
    (drop : ∀ {x y}, child x y → rank x<rank y)
    (dive : ∀ {x y z}, R x y → child y z → R x z) :
    Good (fun x y : Under child f => R x.val y.val) := by
  classical
  intro g gb
  let parent (i : Nat) := (g i).property.choose
  obtain ⟨p,⟨k,hk⟩,low⟩ := minimum (P:=fun p => ∃ k, parent k=p)
    ⟨parent 0,0,rfl⟩
  let h (i : Nat) := if i<p then f i else (g (k+(i-p))).val
  have agreement : Agree p h f := fun i lt => by simp [h,lt]
  have hb : Bad R h := by
    intro i j lt
    by_cases jp : j<p
    · simpa [h,jp,show i<p by omega] using bad i j lt
    by_cases ip : i<p
    · simp only [h,if_pos ip,if_neg jp]
      intro r
      have up := dive r (g (k+(j-p))).property.choose_spec
      apply bad i (parent (k+(j-p))) _ up
      have bound := low _ ⟨k+(j-p),rfl⟩
      omega
    · simpa [h,ip,jp] using gb (k+(i-p)) (k+(j-p)) (by omega)
  have impossible := least p h hb agreement
  have hp := (g k).property.choose_spec
  change child (g k).val (f (parent k)) at hp
  rw [hk] at hp
  have := drop hp
  simp [h] at impossible
  omega

theorem pigeon (k : Nat) (f : Nat → Nat) (bound : ∀ i, i≤k → f i<k) :
    ∃ i j, i<j ∧ j≤k ∧ f i=f j := by
  induction k generalizing f with
  | zero => exact (Nat.not_lt_zero _ (bound 0 (by omega))).elim
  | succ k ih =>
    by_cases h : ∃ i, i≤k ∧ f i=f (k+1)
    · obtain ⟨i,small,eq⟩ := h
      exact ⟨i,k+1,by omega,by omega,eq⟩
    · let drop (x : Nat) := if x<f (k+1) then x else x-1
      have ne (i : Nat) (hi : i≤k) : f i ≠ f (k+1) := fun eq => h ⟨i,hi,eq⟩
      have top := bound (k+1) (by omega)
      obtain ⟨i,j,lt,le,eq⟩ := ih (fun i => drop (f i)) (by
        intro i hi
        have := bound i (by omega)
        have := ne i hi
        dsimp [drop]; split <;> omega)
      refine ⟨i,j,lt,by omega,?_⟩
      have := ne i (by omega)
      have := ne j le
      dsimp [drop] at eq
      split at eq <;> split at eq <;> omega

#print axioms smallGood
end MinimalBad
