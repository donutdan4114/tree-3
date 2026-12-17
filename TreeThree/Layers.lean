import TreeThree.Bound

/-!
Attainability of the entire descending comb construction in FourFork.md and
TopLayers.md. The upper bound in those notes is outside the scope of this file.
-/

namespace TreeThree.Layers
open TreeResearch CombLevels
open TreeThree.Bound (ack ack_mono_right ack_lower words)

/-- Next turn of a single layer of combs with m forks.
At the minimum viable turn the only play is the pure m-fork comb. -/
def step (m t : Nat) : Nat :=
  if t < 2*m+1 then t else
  if t = 2*m+1 then t+1 else ack (m+2) (t-(2*m+2)) + (2*m+1)

/-- Play all counts from low+count−1 down to low, starting at turn t. -/
def run (low : Nat) : Nat → Nat → Nat
  | 0, t => t
  | count+1, t => step low (run (low+1) count t)

/-- Highest affordable fork count. -/
def top (t : Nat) := (t-1)/2

/-- Endpoint after all initially affordable layers down through three forks. -/
def endpoint (t : Nat) := run 3 (top t - 2) t

theorem step_advances (m t : Nat) : t ≤ step m t := by
  unfold step
  split
  · omega
  split
  · omega
  · have := ack_lower (m+2) (t-(2*m+2))
    omega

theorem step_mono (m : Nat) {a b : Nat} (h : a ≤ b) :
    step m a ≤ step m b := by
  have ahead := ack_lower (m+2) (b-(2*m+2))
  unfold step at *
  have comp := ack_mono_right (m+2) (Nat.sub_le_sub_right h (2*m+2))
  split_ifs <;> omega

theorem run_mono (low count : Nat) {a b : Nat} (h : a ≤ b) :
    run low count a ≤ run low count b := by
  induction count generalizing low with
  | zero => exact h
  | succ count ih => exact step_mono low (ih (low+1))

theorem run_extra (low count t : Nat) : run low count t ≤ run low (count+1) t := by
  induction count generalizing low with
  | zero => exact step_advances low t
  | succ count ih => exact step_mono low (ih (low+1))

theorem run_more (low t : Nat) {m n : Nat} (h : m ≤ n) :
    run low m t ≤ run low n t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (run_extra _ _ _)

theorem endpoint_mono {a b : Nat} (h : a ≤ b) : endpoint a ≤ endpoint b := by
  unfold endpoint
  apply Nat.le_trans (run_mono 3 (top a - 2) h)
  apply run_more
  unfold top
  omega

private theorem pure_size (m : Nat) :
    weight ⟨0,List.replicate m 0⟩ = 2*m+1 := by
  have zero : (List.replicate m (0 : Nat)).sum = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  simp [weight,forks,zero,Nat.add_comm]

theorem layer (m t : Nat) :
    ∃ xs : List Word, TreeLegal t (xs.map tree) ∧
      (∀ x ∈ xs, forks x = m) ∧ t + xs.length = step m t := by
  unfold step
  split
  · exact ⟨[],trivial,by simp,rfl⟩
  split
  · let x : Word := ⟨0,List.replicate m 0⟩
    refine ⟨[x], ⟨?_,by simp,trivial⟩,?_,rfl⟩
    · rw [cost, pure_size]; omega
    · simp [x,forks]
  · have eq : t-(2*m+2)+1+(2*m+1) = t := by omega
    have h := words m (t-(2*m+2))
    rw [eq] at h
    exact h

/-- Realization with exact next turn and a lower bound on every fork count. -/
theorem blocks (low count t : Nat) :
    ∃ xs : List Word, TreeLegal t (xs.map tree) ∧
      (∀ x ∈ xs, low ≤ forks x) ∧ t + xs.length = run low count t := by
  induction count generalizing low with
  | zero => exact ⟨[],trivial,by simp,rfl⟩
  | succ count ih =>
    obtain ⟨xs,hx,dx,lx⟩ := ih (low+1)
    obtain ⟨ys,hy,dy,ly⟩ := layer low (run (low+1) count t)
    refine ⟨xs ++ ys,?_,?_,?_⟩
    · rw [List.map_append]
      refine DecimalExchange.join hx ?_ ?_
      · rw [List.length_map,lx]
        exact hy
      · intro a ha b hb cmp
        obtain ⟨x,h,rfl⟩ := List.mem_map.mp ha
        obtain ⟨y,k,rfl⟩ := List.mem_map.mp hb
        have := forkMono cmp
        have := dx x h
        have := dy y k
        omega
    · intro x h
      rcases List.mem_append.mp h with left|right
      · exact Nat.le_trans (Nat.le_succ _) (dx x left)
      · exact (dy x right).ge
    · rw [run,List.length_append,←Nat.add_assoc,lx]
      exact ly

theorem attainable (t : Nat) :
    ∃ xs, TreeLegal t xs ∧ StandardTree.Permit ThreeOrMore xs ∧
      t + xs.length = endpoint t := by
  obtain ⟨xs,legal,dim,len⟩ := blocks 3 (top t - 2) t
  refine ⟨xs.map tree,legal,?_,by rw [List.length_map]; exact len⟩
  intro T hT
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hT
  exact ⟨x,canonical _,dim x hx⟩

/-- Lower bound on the height in the tower formula. Parameter r=0 is TREE(3). -/
theorem height (r t : Nat) (fit : t ≤ TREEn.u r) : endpoint t ≤ TREEn.w r := by
  obtain ⟨xs,legal,ok,len⟩ := attainable t
  have cap := (GlobalExchange.peakSpec (TREEn.u r) ThreeOrMore).2 xs
    (TreeResearch.relax legal fit) ok
  unfold TREEn.w
  omega

#print axioms height
#print axioms endpoint_mono
end TreeThree.Layers
