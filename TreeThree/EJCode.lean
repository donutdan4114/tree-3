import TreeThree.EJReflect

/-! Mixed terms begin at an old root of degree at least two.
Pure terms begin at the unique zero of a marker. Neither can start
on a unary one of the padding. -/
namespace TreeThree.EJ
open NativeBranches FundingShapes EJPrelude
open Opening (after)
open OpeningHC (E₀)
open Small (hit E)

inductive Plan where
  | pure (k : Nat)
  | mixed (x : Old)

def before : Plan → Bi
  | .pure k => EChain.star k
  | .mixed x => source x

def body : Plan → Bi
  | .pure k => M k
  | .mixed x => build x

theorem planExists (x : EChain.Obj) : ∃ p : Plan, Same (before p) (EChain.raw x) := by
  rcases splitAll x with ⟨t,h⟩ | ⟨k,rfl⟩
  · exact ⟨.mixed t,h⟩
  exact ⟨.pure k,EChain.self _,EChain.self _⟩

noncomputable def plan (T : Small.Bi) :=
  (planExists (EChain.view (BinaryNative.top T))).choose

theorem planSpec (T : Small.Bi) :
    Same (before (plan T)) (EChain.raw (EChain.view (BinaryNative.top T))) :=
  (planExists (EChain.view (BinaryNative.top T))).choose_spec

noncomputable def code (d : Nat) (T : Small.Bi) := stem C d (body (plan T))

theorem planSize {T : Small.Bi} (ht : after hit E₀ T) : (before (plan T)).nodes.length = T.n := by
  rw [←EChain.rawSize ht]
  exact Nat.le_antisymm (EChain.mono (planSpec T).1) (EChain.mono (planSpec T).2)

theorem planMark {T : Small.Bi} (ht : after hit E₀ T) : Has (before (plan T)) :=
  into (EChain.mark ht) (planSpec T).2

private theorem comp {S T U : Small.Bi} (a : E S T) (b : E T U) : E S U := by
  obtain ⟨f⟩ := a
  obtain ⟨g⟩ := b
  exact ⟨g.comp f⟩

theorem original {T : Small.Bi} (ht : after hit E₀ T) :
    E T (real (before (plan T))) ∧ E (real (before (plan T))) T := by
  obtain ⟨a,b⟩ := EChain.original ht
  exact ⟨comp a ((NativeBranches.exact ..).mp (planSpec T).2),
    comp ((NativeBranches.exact ..).mp (planSpec T).1) b⟩

private theorem tests {P : Small.Bi} (p : P ∈ OpeningFour.groupJ ++ [OpeningFour.four .bent 1 1 1 0]) :
    E P (real (test 2)) ∨ E P (real (test 1)) ∨ E P (real angled) := by
  simp only [OpeningFour.groupJ,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at p
  rcases p with rfl|rfl|rfl
  · left; rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
  · right; left; rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
  right; right; rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)

theorem good {P T : Small.Bi} (p : P ∈ OpeningFour.groupJ ++ [OpeningFour.four .bent 1 1 1 0]) (ht : after hit E₀ T)
    (no : ¬ E P T) : Good (before (plan T)) := by
  have reject (Y : Bi) (a : E P (real Y)) : ¬ Enters Y (before (plan T)) :=
    fun e => no (comp a (comp ((NativeBranches.exact ..).mp e) (original ht).2))
  exact (tests p).imp (reject _) (fun h => h.imp (reject _) (reject _))

theorem bodyReflect {x y : Plan} (g : Good (before y)) (cmp : Enters (body x) (body y)) :
    Enters (before x) (before y) := by
  cases x with
  | pure k =>
    cases y with
    | pure l => exact EChain.starMono (markerOrder cmp)
    | mixed t => exact reflectMarker cmp
  | mixed s =>
    cases y with
    | pure l =>
      obtain ⟨k,a,h,e⟩ := tall s
      exact (notMarker h l (into e cmp)).elim
    | mixed t => exact reflectOld g cmp

theorem embedStem (X : Bi) (d : Nat) : Enters X (stem C d X) := by
  induction d with
  | zero => exact EChain.self _
  | succ d ih =>
    exact into ih (rootChild (a:=fun _ : Fin 1 => stem C d X) 0)

theorem peelStem (x : Plan) (Y : Bi) (e : Nat) (h : Enters (body x) (stem C e Y)) :
    Enters (body x) Y := by
  induction e with
  | zero => exact h
  | succ e ih =>
    apply ih
    rw [FundingShapes.stem] at h
    cases x with
    | pure k =>
      rcases (constructorLaw ..).mp h with ⟨bad,_⟩|⟨_,dive⟩
      · contradiction
      exact dive
    | mixed t =>
      cases t with
      | @node m ks xs =>
        rw [body,node] at h
        obtain ⟨_,dive⟩ := forcedDive _ _ _ _ (arity m ks) h
        exact dive

theorem reflection {P S T : Small.Bi} {d e : Nat}
    (p : P ∈ OpeningFour.groupJ ++ [OpeningFour.four .bent 1 1 1 0]) (hs : after hit E₀ S) (ht : after hit E₀ T)
    (no : ¬ E P T) (cmp : E (real (code d S)) (real (code e T))) : E S T := by
  have bare := peelStem (plan S) (body (plan T)) e
    (into (embedStem _ d) ((NativeBranches.exact ..).mpr cmp))
  exact comp (original hs).1 (comp ((NativeBranches.exact ..).mp
    (bodyReflect (good p ht no) bare)) (original ht).2)

theorem padded (X : Bi) (d : Nat) : (stem C d X).nodes.length = X.nodes.length + d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [FundingShapes.stem,unary,GoucherSize.sizeGraft]
    simp [List.finRange,List.ofFn_succ,ih]
    omega

theorem strict (T : Small.Bi) {d e : Nat} (lt : d < e) :
    (code d T).nodes.length < (code e T).nodes.length := by
  rw [code,code,padded,padded]
  omega

#print axioms reflection
#print axioms strict
end TreeThree.EJ
