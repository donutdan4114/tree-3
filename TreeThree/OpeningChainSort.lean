import TreeThree.OpeningMark

/-! Rearrange an injection inside each fibre of a target key. A maximum
of the depth product sum has no inversions, since swapping an inverted
pair preserves the allowed keys and strictly increases the sum. -/
namespace TreeThree.OpeningChain

private theorem better {a b c d : Nat} (ab : a < b) (dc : d < c) :
    b*d + a*c < b*c + a*d := by
  have lt := Nat.mul_lt_mul_of_pos_right ab (Nat.sub_pos_of_lt dc)
  have decomp (k : Nat) : k*d + k*(c-d) = k*c := by
    rw [←Nat.mul_add,Nat.add_sub_cancel' dc.le]
  have f := decomp a
  have g := decomp b
  omega

theorem arrange {α β γ : Type} [Fintype α] [Fintype β]
    (key : β → γ) (s : α → Nat) (t : β → Nat) (f : α → β) (inj : Function.Injective f) :
    ∃ g : α → β, Function.Injective g ∧ (∀ x, key (g x) = key (f x)) ∧
      ∀ x y, key (g x) = key (g y) → s x < s y → t (g x) ≤ t (g y) := by
  classical
  let good (g : α → β) := Function.Injective g ∧ ∀ x, key (g x) = key (f x)
  let maps := Finset.univ.filter good
  have inside (g : α → β) : g ∈ maps ↔ good g := by simp [maps]
  let wt (g : α → β) (x : α) := s x * t (g x)
  have start : maps.Nonempty := ⟨f,(inside f).mpr ⟨inj,fun _ => rfl⟩⟩
  obtain ⟨g,hg,best⟩ := Finset.exists_max_image maps (fun g => ∑ i, wt g i) start
  obtain ⟨mono,same⟩ := (inside g).mp hg
  refine ⟨g,mono,same,?_⟩
  intro x y h sx
  by_contra inverted
  have neq : x ≠ y := fun e => (Nat.ne_of_lt sx) (congrArg s e)
  let u := Equiv.swap x y
  let q := g ∘ u
  have image (i : α) : key (q i) = key (f i) := by
    rw [←same]
    by_cases a : i=x
    · subst i
      simpa [q,u] using h.symm
    by_cases b : i=y
    · subst i
      simpa [q,u] using h
    simp [q,u,Equiv.swap_apply_of_ne_of_ne a b]
  have bound := best q ((inside q).mpr ⟨mono.comp u.injective,image⟩)
  let rest := (Finset.univ.erase x).erase y
  have part (r : α → β) : (∑ i, wt r i) = (∑ i ∈ rest, wt r i) + wt r y + wt r x := by
    rw [←Finset.sum_erase_add Finset.univ (wt r) (Finset.mem_univ x)]
    rw [←Finset.sum_erase_add (Finset.univ.erase x) (wt r)
      (Finset.mem_erase.mpr ⟨Ne.symm neq,Finset.mem_univ y⟩)]
  have eq : (∑ i ∈ rest, wt q i) = ∑ i ∈ rest, wt g i := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨b,hr⟩ := Finset.mem_erase.mp hi
    have a := (Finset.mem_erase.mp hr).1
    simp only [wt,q,Function.comp_apply,u,Equiv.swap_apply_of_ne_of_ne a b]
  rw [part g,part q,eq,Nat.add_assoc,Nat.add_assoc _ (wt g y)] at bound
  have cost := Nat.le_of_add_le_add_left bound
  simp only [wt,q,Function.comp_apply,u,Equiv.swap_apply_left,Equiv.swap_apply_right] at cost
  exact (Nat.not_le_of_lt (better sx (Nat.lt_of_not_ge inverted))) cost

#print axioms arrange
end TreeThree.OpeningChain
