import TreeThree.TrioNatural
import TreeThree.WidthBoostRows

/-! At stage d the three components are a singleton, a path with d+1
vertices, and a one-colour tree with d unary vertices above it. Lowering
d leaves a path too small for either of the earlier non-singletons. -/
namespace TreeThree.Trio
open TreeResearch GlobalExchange NativeBranches FundingShapes
open EJ (Has)
open QuadPhase (Plain Play Match cost erase)
open WidthBoost (line clearLine lineLength pad padLength padOrder)
open NativeAddresses (present isomorphism)
open MultiOrder (mono monoOrder)
open GoucherRuns (weak)
open MarkerGrowth (iterate)

variable {d i j n t x : Nat} {U V : TreeResearch.Tree 1}

namespace Steps

noncomputable def arm (d : Nat) (U : TreeResearch.Tree 1) := pad 1 d (present (mono (1 : Fin 2) U))
noncomputable def move (d : Nat) (U : TreeResearch.Tree 1) := erase (low (line d) (arm d U))

theorem armLength (d : Nat) (U : TreeResearch.Tree 1) :
    (arm d U).nodes.length = U.n+d := by
  rw [arm,padLength,NativeAddresses.size]
  rfl

theorem clear (d : Nat) (U : TreeResearch.Tree 1) : Plain (low (line d) (arm d U)) := by
  have p : ¬ Has (present (mono (1 : Fin 2) U)) := WidePure.only (fun _ => rfl)
  exact lowPlain (clearLine d) (stems p d).1

theorem fee (d : Nat) (U : TreeResearch.Tree 1) : cost (move d U) = U.n + 2 + 2*d := by
  change 1 + (line d).nodes.length + (arm d U).nodes.length = _
  rw [lineLength,armLength]
  omega

theorem middle (lo : 1 ≤ d) (U : TreeResearch.Tree 1) : Middle (move d U) := by
  refine ⟨0,rfl,?_⟩
  intro j ne
  have pos := U.nonempty
  rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
  · change 2 ≤ (line d).nodes.length
    rw [lineLength]
    omega
  change 2 ≤ (arm d U).nodes.length
  rw [armLength]
  omega

theorem reflect (h : Match (move d U) (move d V)) : Nonempty (TreeResearch.Embedding U V) := by
  have cmp := strip (QuadPhase.eraseOrder (clear d U) (clear d V) h)
  have e := padOrder (U:=present (mono (1 : Fin 2) U)) (V:=present (mono (1 : Fin 2) V)) d cmp
  obtain ⟨f,_,_⟩ := isomorphism (mono (1 : Fin 2) U)
  obtain ⟨_,g,_⟩ := isomorphism (mono (1 : Fin 2) V)
  obtain ⟨a⟩ := (NativeBranches.exact ..).mp e
  exact (monoOrder (1 : Fin 2) _ _).mp ⟨g.comp (a.comp f)⟩

theorem separate (lt : j < i) : ¬ Match (move i U) (move j V) := by
  intro h
  rcases splitLow (QuadPhase.eraseOrder (clear i U) (clear j V) h) with ⟨e,_⟩|⟨_,e⟩
  · have := EChain.mono e
    rw [lineLength,lineLength] at this
    omega
  have hsize := EChain.mono e
  have := U.nonempty
  rw [armLength,lineLength] at hsize
  omega

theorem encode {b : Nat} {us : List (TreeResearch.Tree 1)}
    (ok : TreeLegal b us) (fit : b+2+2*d ≤ t) : Play t (us.map (move d)) := by
  induction us generalizing b t with
  | nil => trivial
  | cons U us ih =>
    refine ⟨?_,?_,ih ok.2.2 (by omega)⟩
    · have := ok.1
      exact (fee d U).le.trans (by omega)
    intro V m e
    obtain ⟨W,h,rfl⟩ := List.mem_map.mp m
    exact ok.2.1 W h (reflect e)

theorem stage (fit : x+3+2*d ≤ t) :
    ∃ ys, Play t ys ∧ ys.length = weak x ∧ ∀ v ∈ ys, ∃ U, v = move d U := by
  obtain ⟨us,run,_,size⟩ := (peakSpec (x+1) (fun _ : TreeResearch.Tree 1 => True)).1
  refine ⟨_,encode (d:=d) run fit,(List.length_map ..).trans size,?_⟩
  intro v m
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp m
  exact ⟨U,rfl⟩

/-- Each stage adds its play length to the clock and saves two
vertices in overhead. Either gain can fund the next stage. -/
theorem series {f : Nat → Nat} (step : ∀ y, f y ≤ y + weak y + 2)
    (fit : x+3+2*(n+1) ≤ t) :
    ∃ ys, Play t ys ∧ weak (iterate f n x) + n ≤ ys.length ∧
      ∀ v ∈ ys, ∃ d U, 1 ≤ d ∧ d ≤ n+1 ∧ v = move d U := by
  induction n generalizing x t with
  | zero =>
    obtain ⟨us,ok,len,all⟩ := stage fit
    refine ⟨us,ok,len.ge,?_⟩
    intro v m
    obtain ⟨U,rfl⟩ := all v m
    exact ⟨1,U,le_rfl,le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨us,ok,len,all⟩ := stage fit
    obtain ⟨ys,leg,big,each⟩ := ih (x:=f x) (t:=t+us.length) (by have := step x; omega)
    have run := DecimalExchange.join ok leg (by
      intro u a v b
      obtain ⟨U,rfl⟩ := all u a
      obtain ⟨d,V,_,le,rfl⟩ := each v b
      exact separate (by omega))
    refine ⟨_,run,?_,?_⟩
    · rw [List.length_append,iterate]
      have := GoucherRuns.weakGrow x
      omega
    intro v m
    rcases List.mem_append.mp m with k|k
    · obtain ⟨U,rfl⟩ := all v k
      exact ⟨_,U,by omega,le_rfl,rfl⟩
    obtain ⟨d,V,lo,le,rfl⟩ := each v k
    exact ⟨d,V,lo,by omega,rfl⟩

end Steps

theorem middleSteps {f : Nat → Nat} (step : ∀ y, f y ≤ y + weak y + 2)
    (fit : x+3+2*(n+1) ≤ t) : weak (iterate f n x) + n ≤ middle t := by
  obtain ⟨ys,ok,len,all⟩ := Steps.series step fit
  refine len.trans ((middleSpec t).2 ys ok ?_)
  intro v m
  obtain ⟨d,U,lo,_,rfl⟩ := all v m
  exact Steps.middle lo U

theorem middleLower {n x t : Nat} (lo : 1 ≤ n) (fit : x+3+2*n ≤ t) :
    iterate weak n x ≤ middle t := by
  cases n with
  | zero => omega
  | succ n =>
    rw [SafeGrowth.last]
    exact (Nat.le_add_right _ _).trans (middleSteps (f:=weak) (by intro y; omega) fit)

#print axioms middleSteps
#print axioms middleLower
end TreeThree.Trio
