import Linked

/-! Translate every legal sequence of the two-register carriers into
the double phase. Only the two code-bearing branches need recolouring.
The frame is supplied by the local phase theorem. -/
noncomputable section
namespace TreeBounds.LocalCarrier

open TreeThree NativeBranches
open FundingShapes (Bi B C)
open Rose OrdinalTrees OpeningShapes
open TreeThree.MarkedNext (Double duo duoValid duoSize duoOrder)

private def colour (a : Fin 3) : Fin 2 := if a = 1 then FundingShapes.B else C

private def arm : T → Bi
  | .node a _ kids => graft (colour a) (fun i => arm (kids i))

private theorem cost (t : T) : (arm t).nodes.length = t.mass := by
  induction t with
  | node a n f ih =>
    rw [arm, GoucherSize.sizeGraft, Rose.mass, List.finRange, List.map_ofFn, List.sum_ofFn]
    exact congrArg (1 + ·) (Finset.sum_congr rfl (fun i _ => ih i))

private inductive Binary : T → Prop
  | node {a : Fin 3} {n : ℕ} {f : Fin n → T} (h : a ≠ 2)
      (children : ∀ i, Binary (f i)) : Binary (.node a n f)

private theorem binary {k : ℕ} {t : T} (h : Palette k t) : Binary t := by
  induction h with
  | blue _ _ _ ih => exact .node (by decide) ih
  | @red i =>
    have paths (r : ℕ) : Binary (bluePath r) := by
      induction r with
      | zero => exact .node (by decide) (fun j => Fin.elim0 j)
      | succ d ih => exact .node (by decide) (fun _ => ih)
    cases i with
    | zero => exact .node (by decide) (fun j => Fin.elim0 j)
    | succ i => exact .node (by decide) (fun _ => paths i)

private theorem reflect {s t : T} (x : Binary s) (y : Binary t)
    (e : Enters (arm s) (arm t)) : Home Eq s t := by
  induction y generalizing s with
  | @node b n g bt sub ih =>
    cases x with
    | @node a m f at' rest =>
      rw [arm, arm] at e
      rcases (constructorLaw ..).mp e with ⟨eq, inj, one, each⟩ | ⟨j, h⟩
      · have same : a = b := by
          fin_cases a <;> fin_cases b <;> first | rfl | contradiction
        exact .root same ⟨inj, fun {_ _} => one _ _⟩ (fun i => ih _ (rest i) (each i))
      · rw [← arm] at h
        exact .dive j (ih j (.node at' rest) h)

private theorem clear {t : T} (h : Palette 0 t) : ¬ EJ.Has (arm t) := by
  induction h with
  | red h => omega
  | blue n f _ ih =>
    rw [arm]
    exact fun hit => (EJ.hasNode.mp hit).elim (fun i bad => ih i bad)

private theorem marked {t : T} (h : Home Eq (OrdinalTrees.leaf 1) t) : EJ.Has (arm t) := by
  induction t with
  | node a n f ih =>
    rw [arm]
    by_cases red : a = 1
    · subst a
      exact EJ.hasRoot _
    rw [colour, if_neg red]
    cases h with
    | dive i e => exact EJ.hasNode.mpr ⟨i, ih i e⟩
    | root eq _ _ => exact (red (Eq.symm eq)).elim

private theorem clean {t : T} (h : Palette 3 t) : Shift.Clean (arm t) := by
  induction h with
  | blue n f _ ih =>
    rw [arm]
    exact ⟨T5.Good.node (fun i => (ih i).1), T5.Good.node (fun i => (ih i).2)⟩
  | @red i hi =>
    have eq : arm (mark i) = EChain.tag i := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl|rfl|rfl <;> rfl
    rw [eq]
    have ok := DModel.limitedTag (k:=i) (by omega)
    have stop {w : Bi} (pay : Shift.Payload w) : T5.Good w (EChain.tag i) := by
      refine ⟨ok.1,ok.2.1,?_⟩
      intro fit
      have m := EChain.mono fit
      rw [pay.size,EChain.tagSize] at m
      omega
    exact ⟨stop (.inr rfl),stop (.inl rfl)⟩

private theorem pairPalette {k : ℕ} {u p : T} (a : Palette k u) (b : Clock p) :
    Palette k (pair u p) := by
  apply Palette.blue
  have c := blue_of_no_colours b.1 b.2.2 k
  intro i
  change Fin 2 at i
  fin_cases i <;> first | exact a | exact c

private theorem anchoredMonotone {a b c d : T} (x : Home Eq a c) (y : Home Eq b d) :
    Home Eq (anchored a b) (anchored c d) := by
  refine .root rfl (Function.Embedding.refl _) ?_
  intro i
  change Fin 3 at i
  fin_cases i
  · exact Home.refl (mark 3)
  · exact x
  · exact y

private def Target := Double UpperGhost.P UpperGhost.Y (DPrelude.green 2)

private def armCode (a b : T) := duo (DPrelude.green 2) (arm a) (arm b)

private theorem price (a b : T) :
    (armCode a b).nodes.length ≤ size (anchored a b).physical := by
  have le := (home_of_physical (PhysicalPresentation.equivalent (anchored a b).physical).2).mass_le
  rw [PhysicalPresentation.mass_eq_size] at le
  refine Eq.trans_le ?_ le
  rw [armCode, duoSize UpperGhost.order.payload, cost, cost]
  change _ = (Rose.node (0 : Fin 3) 3 [mark 3,a,b].get).mass
  rw [mass]
  simp [Fin.sum_univ_succ]
  omega

private theorem actual {a b : T} (pa : Palette 3 a) (pb : Palette 0 b) :
    Target (real (armCode a b)) :=
  duoValid UpperGhost.order (clean pa) (clear pb)

private theorem faithful {a b c d : T}
    (p : Palette 3 a) (q : Palette 0 b) (z : Home Eq (OrdinalTrees.leaf 1) a)
    (r : Palette 3 c) (s : Palette 0 d)
    (h : Small.E (real (armCode a b)) (real (armCode c d))) :
    Embeds (anchored a b).physical (anchored c d).physical := by
  have hit := (NativeBranches.exact ..).mpr h
  have f := duoOrder UpperGhost.order.payload (marked z) (clean r) (clear s) hit
  exact physical_of_home (anchoredMonotone
    (reflect (binary p) (binary r) f.1) (reflect (binary q) (binary s) f.2))

private def IsCarrier (u : TreeBounds.Tree 3) :=
  ∃ (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) (p : T), Clock p ∧ u = (carrier hi lo p).physical

private theorem sides {u : TreeBounds.Tree 3} (h : IsCarrier u) :
    ∃ a b, Palette 3 a ∧ Palette 0 b ∧ Home Eq (OrdinalTrees.leaf 1) a ∧
      u = (anchored a b).physical := by
  obtain ⟨hi, lo, p, clock, rfl⟩ := h
  refine ⟨pair (redCode lo) p, pair (blueCode hi) p, ?_, ?_, ?_, rfl⟩
  · exact pairPalette (fromCode (chosen_code 3 _)) clock
  · exact pairPalette (fromCode (chosen_code 0 _)) clock
  exact (red_occurs lo).trans (child_in (pair (redCode lo) p) (0 : Fin 2))

private theorem replay {ys : List (TreeBounds.Tree 3)} {k : ℕ}
    (fit : FitsFrom k ys) (bad : Bad ys) (enc : ∀ u ∈ ys, IsCarrier u) :
    ∃ xs : List Small.Bi, TreeResearch.TreeLegal k xs ∧ xs.length = ys.length ∧
      ∀ x ∈ xs, ∃ a b, Palette 3 a ∧ Palette 0 b ∧
        x = real (armCode a b) ∧ (anchored a b).physical ∈ ys := by
  induction ys generalizing k with
  | nil => exact ⟨[], trivial, rfl, by simp⟩
  | cons u ys ih =>
    obtain ⟨a, b, p, q, z, rfl⟩ := sides (enc u (.head _))
    obtain ⟨apart, tail⟩ := List.pairwise_cons.mp bad
    obtain ⟨xs, ok, n, every⟩ := ih fit.2 tail (fun t ht => enc t (.tail _ ht))
    refine ⟨real (armCode a b) :: xs, ⟨(price a b).trans fit.1, ?_, ok⟩, by simp [n], ?_⟩
    · intro t ht h
      obtain ⟨c, d, r, s, rfl, mem⟩ := every t ht
      exact apart _ mem (faithful p q z r s h)
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · exact ⟨a, b, p, q, rfl, .head _⟩
      obtain ⟨c, d, r, s, eq, mem⟩ := every t h
      exact ⟨c, d, r, s, eq, .tail _ mem⟩

/-- The whole physical run fits in the double phase, at its original
starting allowance, without consuming any of the following open phases. -/
theorem map {ys : List (TreeBounds.Tree 3)} {k : ℕ} (fit : FitsFrom k ys) (bad : Bad ys)
    (enc : ∀ u ∈ ys, ∃ (hi : Set.Iio (S 0)) (lo : Set.Iio (S 3)) (p : T),
      Clock p ∧ u = (carrier hi lo p).physical) :
    ys.length ≤ GlobalExchange.peak k
      (Double UpperGhost.P UpperGhost.Y (DPrelude.green 2)) := by
  obtain ⟨xs, ok, n, every⟩ := replay fit bad enc
  rw [←n]
  apply (GlobalExchange.peakSpec ..).2 xs ok
  intro x hx
  obtain ⟨a, b, pa, pb, rfl, _⟩ := every x hx
  exact actual pa pb

#print axioms map

end TreeBounds.LocalCarrier
end
