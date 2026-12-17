import NativeMatching
/-! A list of positions along one continuing branch reflects embedding once
the off-spine branches have been matched. The matched positions may be
arbitrarily far apart. No order on native siblings is used. -/
namespace BinarySpine
open StandardTree NativeWQO

abbrev TreePoint := Point 1
abbrev Next := (p : TreePoint) → Option (Branch p)
def Side (n : Next) (p : TreePoint) := {i : Branch p // n p≠some i}
def Frame (n : Next) (s t : TreePoint) :=
  ∃ g : Side n s → Side n t, (∀ i j, g i=g j → i=j) ∧
    ∀ i, Below (pointAt s i.val) (pointAt t (g i).val)

private noncomputable def room (p : TreePoint) := p.tree.n-depth p.tree p.root

private theorem short (p : TreePoint) (i : Branch p) : room (pointAt p i)<room p := by
  have lt := depthStrict i.property.1 i.property.2.1
  have ub := depthBound i.val
  dsimp [pointAt,room]; omega

noncomputable def spine (n : Next) (p : TreePoint) : List TreePoint :=
  p::match n p with
    | none => []
    | some i => spine n (pointAt p i)
termination_by room p
decreasing_by exact short ..

noncomputable def rest (n : Next) (p : TreePoint) :=
  match n p with | none => [] | some i => spine n (pointAt p i)

theorem unfoldSpine (n : Next) (p : TreePoint) : spine n p=p::rest n p := by
  rw [spine]; rfl

private theorem align (n : Next) (s t : TreePoint) (hit : Frame n s t)
    (continuation : ∀ i : Branch s, n s=some i →
      ∃ j : Branch t, n t=some j ∧ Below (pointAt s i) (pointAt t j)) : Below s t := by
  classical
  obtain ⟨f,inject,side⟩ := hit
  let g (i : Branch s) := if h : n s=some i then (continuation i h).choose else (f ⟨i,h⟩).val
  have on (i : Branch s) (h : n s=some i) : n t=some (g i) := by
    dsimp [g]; rw [dif_pos h]; exact (continuation i h).choose_spec.1
  have off (i : Branch s) (h : n s≠some i) : n t≠some (g i) := by
    dsimp [g]; rw [dif_neg h]; exact (f ⟨i,h⟩).property
  apply glue (Subsingleton.elim _ _) g
  · intro i j eq
    by_cases a : n s=some i <;> by_cases b : n s=some j
    · exact Option.some.inj (a.symm.trans b)
    · exact ((off j b) ((on i a).trans (congrArg some eq))).elim
    · exact ((off i a) ((on j b).trans (congrArg some eq.symm))).elim
    · simp only [g,dif_neg a,dif_neg b] at eq
      exact congrArg Subtype.val (inject _ _ (Subtype.ext eq))
  · intro i; by_cases h : n s=some i
    · dsimp [g]; rw [dif_pos h]; exact (continuation i h).choose_spec.2
    · dsimp [g]; rw [dif_neg h]; exact side ⟨i,h⟩

private theorem invert {R : α → α → Prop} {x y : α} {xs ys : List α} :
    Sub R (x::xs) (y::ys) → Sub R (x::xs) ys ∨ R x y ∧ Sub R xs ys := by
  intro h; cases h with
  | skip sub => exact Or.inl sub
  | take h sub => exact Or.inr ⟨h,sub⟩

/-- Decoding spine subsequence matching preserves arbitrary native
root-or-dive embeddings, including a dive in the continuing branch. -/
theorem recover (n : Next) (s t : TreePoint)
    (e : Sub (Frame n) (spine n s) (spine n t)) : Below s t := by
  rw [unfoldSpine n s,unfoldSpine n t] at e
  rcases invert e with skip|⟨hit,sub⟩
  · cases ht : n t with
    | none => simp [rest,ht] at skip; cases skip
    | some j =>
      apply (nativeMatchOrDive ..).mpr; right; refine ⟨j,recover n s (pointAt t j) ?_⟩
      rw [←unfoldSpine n s] at skip
      simpa only [rest,ht] using skip
  · apply align n s t hit
    intro i hi
    cases ht : n t with
    | none =>
      simp only [rest,hi,ht,unfoldSpine n (pointAt s i)] at sub; cases sub
    | some j =>
      refine ⟨j,rfl,recover n (pointAt s i) (pointAt t j) ?_⟩
      simpa only [rest,hi,ht] using sub
termination_by room t
decreasing_by all_goals exact short ..

#print axioms recover
end BinarySpine
