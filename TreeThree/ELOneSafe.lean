import TreeThree.ELOneReflect

/-! Every zero in a mixed code is terminal. Every pure code has
only its root labelled zero. These two families cannot compare. -/
namespace TreeThree.ELOne
open NativeBranches FundingShapes EJ
open EJPrelude (M)
open Small (E hit)
open Opening (after)
open OpeningHC (D)

def Terminal (T : Bi) := ∀ {n : Nat} (xs : Fin n → Bi), 0 < n → ¬ Enters (graft B xs) T

theorem terminalLeaf : Terminal (leaf B) := by
  intro n xs pos h
  obtain ⟨i,_⟩ := forcedDive _ _ _ _ pos h
  exact i.elim0

theorem terminalClear {T : Bi} (clear : ¬ Has T) : Terminal T :=
  fun xs _ e => clear (into (hasRoot xs) e)

theorem terminalNode {m : Nat} {ys : Fin m → Bi} (h : ∀ i, Terminal (ys i)) :
    Terminal (graft C ys) := by
  intro n xs pos e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
  · contradiction
  exact h i xs pos dive

theorem terminalStem {T : Bi} (h : Terminal T) (d : Nat) : Terminal (stem C d T) := by
  induction d with
  | zero => exact h
  | succ d ih => exact terminalNode (ys:=fun _ : Fin 1 => stem C d T) (fun _ => ih)

theorem terminalBundle {n : Nat} (ks : Fin n → Nat) : Terminal (bundle ks) := by
  apply terminalNode
  intro i
  cases i using Fin.addCases with
  | left i =>
    rw [arms,join_left]
    exact terminalClear (EChain.blue_not_stem Fin.elim0 _)
  | right j =>
    rw [arms,join_right,extraArm]
    split
    · exact terminalLeaf
    exact terminalClear noGreen

theorem terminalRecord (t : Record) : Terminal t.code := by
  cases t with
  | bare k => exact terminalBundle _
  | chain d p ks => exact terminalStem (terminalBundle ks) _
  | plain T clear =>
    apply terminalNode
    intro i
    rw [cleanKids]
    split
    · exact terminalLeaf
    exact terminalClear clear

theorem terminalMixed {n : Nat} (ts : Fin n → Record) (d : Nat) :
    Terminal (graft C (topKids ts d)) := by
  apply terminalNode
  intro i
  cases i using Fin.addCases with
  | left i => rw [topKids,join_left]; exact terminalRecord _
  | right i => rw [topKids,join_right]; exact terminalLeaf

theorem mixedNo {n : Nat} (ts : Fin n → Record) (d : Nat) :
    ¬ Enters (M 0) (graft C (topKids ts d)) :=
  terminalMixed ts d (fun _ : Fin 1 => leaf C) (by decide)

theorem noLong (k : Nat) {n : Nat} (ts : Fin n → Record) (d : Nat) :
    ¬ Enters (M k) (graft C (topKids ts d)) :=
  fun cmp => mixedNo ts d (into (EJPrelude.markerMin _) cmp)

theorem noRoot {n : Nat} (ts : Fin n → Record) (d k : Nat) :
    ¬ Enters (graft C (topKids ts d)) (M k) :=
  EJPrelude.notMarker (by omega) _

theorem planReflect {s t : Plan} {d e : Nat} (he : e < 61)
    (cmp : Enters (s.code d) (t.code e)) : Enters s.orig t.orig := by
  cases s with
  | pure k =>
    cases t with
    | pure l =>
      rw [Plan.code,Plan.code] at cmp
      have := EJPrelude.markerOrder cmp
      exact EChain.starMono (by omega)
    | mixed us => exact (noLong _ us _ cmp).elim
  | mixed ts =>
    cases t with
    | pure l => exact (noRoot ts _ _ cmp).elim
    | mixed us => exact topMatch cmp

private theorem sub {S T : Bi} {X Y : Small.Bi}
    (a : E (real S) X) (b : E Y (real T)) (c : E X Y) : Enters S T := by
  obtain ⟨f⟩ := a
  obtain ⟨g⟩ := b
  obtain ⟨k⟩ := c
  exact (NativeBranches.exact ..).mpr ⟨g.comp (k.comp f)⟩

theorem terminalAfter {T : Bi} (a : Has T) (h : Terminal T) :
    after hit D (real T) ∧ ¬ E (Small.path 1 0 1) (real T) := by
  constructor
  · apply (EJPrelude.after_iff _).mpr
    refine ⟨?_,h _ (by decide),h _ (by decide)⟩
    obtain ⟨f⟩ := (NativeBranches.exact ..).mp a
    exact ⟨f.f (0 : Fin 1),f.label (0 : Fin 1)⟩
  intro e
  have base : E (real (M 0)) (Small.path 1 0 1) := by
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  exact h (fun _ : Fin 1 => leaf C) (by decide)
    (sub base ((NativeBranches.exact ..).mp (EChain.self _)) e)

theorem pureAfter (k : Nat) :
    after hit D (real (M k)) ∧ ¬ E (Small.path 1 0 1) (real (M k)) := by
  refine ⟨EJPrelude.markerAfter k,?_⟩
  intro e
  have base : E (real (unary C (leaf B))) (Small.path 1 0 1) := by
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  have cmp := sub base ((NativeBranches.exact ..).mp (EChain.self _)) e
  rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨_,dive⟩
  · contradiction
  exact EChain.blue_not_stem Fin.elim0 k (into ((hasNode (xs:=fun _ : Fin 1 => leaf B)).mpr ⟨0,EChain.self _⟩) dive)

theorem planAfter (s : Plan) (d : Nat) :
    after hit D (real (s.code d)) ∧ ¬ E (Small.path 1 0 1) (real (s.code d)) := by
  cases s with
  | pure k => exact pureAfter _
  | mixed ts => exact terminalAfter (hasTop ts d) (terminalMixed ts d)

#print axioms planReflect
#print axioms planAfter
end TreeThree.ELOne
