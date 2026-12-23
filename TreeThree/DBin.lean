import TreeThree.DBinReflect

/-! Replay each star residual with linear cost, using only terminal
zeros and zero-centred chains of order two or three. -/
namespace TreeThree.DBin
open NativeBranches FundingShapes
open DModel (Obj raw view Limited)
open EJPrelude (M)
open Small (E)
open scoped Classical

private def mass {n : Nat} (xs : Fin n → Bi) :=
  ((List.finRange n).map fun i => (xs i).nodes.length).sum

private theorem shellCost {n : Nat} (c : Fin 2) (xs : Fin n → Bi) :
    (shell c xs).nodes.length ≤ 10 + mass xs := by
  have split : (shell c xs).nodes.length = 1 + (mass xs +
      mass (fun _ : Fin (extra c xs) => M (level c))) := by
    rw [shell,GoucherSize.sizeGraft]
    simp only [slots,mass,List.finRange,List.map_ofFn,List.ofFn_add,List.map_append,
      List.sum_append,Function.comp_def,EJ.join_left,EJ.join_right]
  rw [split]
  simp only [mass,List.map_const',EJPrelude.markerSize,List.sum_replicate_nat,
    List.length_finRange]
  unfold extra goal level
  split <;> omega

private theorem costs {α : Type} (f g : α → Nat) (h : ∀ i, f i ≤ 10 * g i) (L : List α) :
    (L.map f).sum ≤ 10*(L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have l := h a
    simp only [List.map_cons,List.sum_cons]
    omega

theorem buildSize (x : Obj) : (build x).nodes.length ≤ 10*(raw x).nodes.length := by
  rw [build_eq,raw_eq,GoucherSize.sizeGraft]
  apply (shellCost _ _).trans
  have bound (i : Fin (parts x).n) :
      ((parts x).cooked i).nodes.length ≤ 10*((parts x).orig i).nodes.length := by
    rcases classify x i with ⟨_,e⟩|⟨t,_,r,b⟩
    · rw [e]; omega
    rw [b,r]
    exact buildSize t
  have le := costs (fun i => ((parts x).cooked i).nodes.length)
    (fun i => ((parts x).orig i).nodes.length) bound (List.finRange (parts x).n)
  unfold mass
  omega
termination_by (raw x).nodes.length
decreasing_by rw [←r]; exact (child x i).2

theorem limited (x : Obj) : Limited (build x) := by
  rw [build_eq]
  apply DModel.limitedNode
  intro i
  cases i using Fin.addCases with
  | left i =>
    rw [slots,EJ.join_left]
    rcases classify x i with ⟨no,e⟩|⟨t,_,r,b⟩
    · apply DModel.limitedFree _ no
      rw [←e]
      exact fun cmp => DModel.clean x (EJ.into cmp (child x i).1)
    rw [b]
    exact limited t
  | right i =>
    rw [slots,EJ.join_right]
    apply DModel.limitedTag
    unfold level
    split <;> decide
termination_by (raw x).nodes.length
decreasing_by rw [←r]; exact (child x i).2

private theorem tests {p : Small.Bi} (m : p ∈ DFour.stars) : ∃ k, E p (real (star k)) := by
  simp only [DFour.stars,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨3,by rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)⟩
  · exact ⟨2,by rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)⟩
  exact ⟨1,by rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)⟩

private theorem sparse {p T : Small.Bi} (m : p ∈ DFour.stars) (h : DGoal.Eligible p T) :
    Sparse (raw (view T)) := by
  obtain ⟨k,⟨f⟩⟩ := tests m
  obtain ⟨g⟩ := (DModel.original h.1).2
  refine ⟨k,fun cmp => ?_⟩
  obtain ⟨e⟩ := (NativeBranches.exact ..).mp cmp
  exact h.2 ⟨g.comp (e.comp f)⟩

private theorem peel (x : Obj) (Y : Bi) (e : Nat) (h : Enters (build x) (stem C e Y)) :
    Enters (build x) Y := by
  induction e with
  | zero => exact h
  | succ e ih =>
    apply ih
    rw [FundingShapes.stem,build_eq] at h
    obtain ⟨_,dive⟩ := forcedDive _ _ _ _ (arity _ _) h
    rw [build_eq]
    exact dive

noncomputable def code (d : Nat) (T : Small.Bi) : Small.Bi :=
  real (stem C d (build (view T)))

theorem codeSize (d : Nat) (T : Small.Bi) : (code d T).n = (build (view T)).nodes.length + d :=
  EJ.padded _ _

theorem works {p : Small.Bi} (m : p ∈ DFour.stars) : DGoal.Works p code where
  fee T h d hd := by
    have le := buildSize (view T)
    rw [DModel.size h.1] at le
    rw [codeSize]
    omega
  grow T _ d e lt _ := by
    rw [codeSize,codeSize]
    omega
  reflect S hs T ht d _ e _ cmp := by
    have bare := peel (view S) (build (view T)) e
      (EJ.into (EJ.embedStem _ d) ((NativeBranches.exact ..).mpr cmp))
    obtain ⟨g⟩ := (NativeBranches.exact ..).mp (reflect _ _ (sparse m hs) (sparse m ht) bare)
    obtain ⟨f⟩ := (DModel.original hs.1).1
    obtain ⟨k⟩ := (DModel.original ht.1).2
    exact ⟨k.comp (g.comp f)⟩
  good T _ d _ := DModel.safe (EJ.into (has (activeBuild _)) (EJ.embedStem _ d))
    (DModel.limitedStem (limited (view T)) d)

#print axioms buildSize
#print axioms limited
#print axioms works
end TreeThree.DBin
