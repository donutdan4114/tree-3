import TreeThree.EChainModel

/-! A marked branch saves two vertices relative to the factor-three
budget. At a mixed root these savings and the root itself cover the
two extra leaves while leaving two spare vertices. -/
namespace TreeThree.EChain
open FundingShapes NativeBranches
open Small (hit E)
open Opening OpeningHC
open BinaryNative (top)

def Marked (x : Obj) := Enters (leaf B) (raw x)

theorem mark {T : Small.Bi} (ht : after hit E₀ T) : Marked (view (top T)) := by
  obtain ⟨i,blue⟩ := OpeningMark.zeroExists ht.1
  obtain ⟨f⟩ := (original ht).1
  apply (NativeBranches.exact ..).mpr
  refine ⟨⟨fun _ => f.f i,?_,?_,?_⟩⟩
  · intro x y _
    exact Subsingleton.elim (α:=Fin 1) x y
  · intro x
    have eq : x = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    rw [eq]
    exact (f.label i).trans blue
  · intro x y
    exact ((real (raw (view (top T)))).idem _).symm

theorem markBranch {n : Nat} {xs : Fin n → Obj} (h : Marked (.one xs)) :
    ∃ i, Marked (xs i) := by
  rcases (constructorLaw ..).mp h with ⟨bad,_⟩|found
  · contradiction
  exact found

theorem encodeMark {x : Obj} (h : Marked x) (b : Bool) (d : Nat) :
    Enters (leaf B) (encode b d x) := by
  induction x generalizing b d with
  | zero k =>
    rw [encode]
    cases lengthen b d k <;> exact (constructorLaw ..).mpr
      (.inl ⟨rfl,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩)
  | @one n xs ih =>
    obtain ⟨i,m⟩ := markBranch h
    rw [encode]
    apply (constructorLaw ..).mpr
    refine .inr ⟨i.castAdd (pad d n),?_⟩
    rw [arm_left]
    exact ih i m false 0

theorem marked {T : Small.Bi} (ht : after hit E₀ T) (b : Bool) (d : Nat) :
    hit (code b d T) := by
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp (encodeMark (mark ht) b d)
  intro no
  have eq : B = C := (f.label (0 : Fin 1)).symm.trans (no _)
  contradiction

def amt (X : Bi) := X.nodes.length

theorem rawStar (k : Nat) : amt (raw (.zero k)) = k+1 := by
  rw [amt,raw,star,GoucherSize.sizeGraft]
  have one : (leaf B).nodes.length = 1 := rfl
  simp [one,List.map_const',Nat.add_comm]

theorem rawOne {n : Nat} (xs : Fin n → Obj) :
    amt (raw (.one xs)) = 1 + ((List.finRange n).map (fun i => amt (raw (xs i)))).sum := by
  rw [amt,raw,GoucherSize.sizeGraft]
  rfl

theorem amount {n : Nat} (xs : Fin n → Obj) (b : Bool) (d : Nat) :
    amt (encode b d (.one xs)) =
      1 + ((List.finRange n).map (fun i => amt (encode false 0 (xs i)))).sum + pad d n := by
  rw [amt,encode,GoucherSize.sizeGraft,List.finRange,List.map_ofFn,List.ofFn_add,List.sum_append]
  have one : (leaf C).nodes.length = 1 := rfl
  simp only [Function.comp_def,arm_left,arm_right,List.finRange,List.map_ofFn,amt,one,List.ofFn_const,
    List.sum_replicate_nat,Nat.mul_one,Nat.add_assoc]

private theorem costs {α : Type} (f g : α → Nat) (h : ∀ i, f i ≤ 3 * g i) (L : List α) :
    (L.map f).sum ≤ 3*(L.map g).sum ∧
    (∀ i ∈ L, f i + 2 ≤ 3*g i → (L.map f).sum + 2 ≤ 3*(L.map g).sum) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have l := h a
    simp only [List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro i m hi
    rcases List.mem_cons.mp m with rfl|m
    · omega
    have := ih.2 i m hi
    omega

theorem fee (x : Obj) :
    amt (encode false 0 x) ≤ 3 * amt (raw x) ∧
    (Marked x → amt (encode false 0 x) + 2 ≤ 3 * amt (raw x)) := by
  induction x with
  | zero k =>
    rw [rawStar,amt,encode,tagSize]
    simp [lengthen]
    omega
  | @one n xs ih =>
    have part := costs (fun i => amt (encode false 0 (xs i)))
      (fun i => amt (raw (xs i))) (fun i => (ih i).1) (List.finRange n)
    rw [amount,rawOne]
    constructor
    · unfold pad
      split <;> omega
    intro m
    obtain ⟨i,_⟩ := markBranch m
    rw [pad,if_neg (show n ≠ 0 by have := i.isLt; omega)]
    omega

theorem feeMarked {n : Nat} (xs : Fin n → Obj) (b : Bool) (d : Nat)
    (h : Marked (.one xs)) :
    amt (encode b d (.one xs)) + 4 ≤ 3*amt (raw (.one xs)) + d := by
  obtain ⟨i,hi⟩ := markBranch h
  have part := (costs (fun i => amt (encode false 0 (xs i)))
    (fun i => amt (raw (xs i))) (fun i => (fee (xs i)).1) (List.finRange n)).2
      i (StandardTree.memAll _) ((fee _).2 hi)
  rw [amount,rawOne,pad,if_neg (show n ≠ 0 by have := i.isLt; omega)]
  omega

variable {T : Small.Bi}

theorem mixedSize (ht : after hit E₀ T) (h : ¬ Pure T) (b : Bool) {d : Nat} (hd : d ≤ 2) :
    (code b d T).n + 2 ≤ 3*T.n := by
  change amt (encode b d (view (top T))) + 2 ≤ _
  have m := mark ht
  have s : amt (raw (view (top T))) = T.n := rawSize ht
  have col := viewColour T
  cases hv : view (top T) with
  | zero k => rw [hv] at col; exact (h (col.mp rfl)).elim
  | one xs =>
    rw [hv] at m s
    have := feeMarked xs b d m
    omega

theorem size (ht : after hit E₀ T) (b : Bool) {d : Nat} (hd : d ≤ 2) :
    (code b d T).n ≤ 3*T.n := by
  by_cases h : Pure T
  · rw [pureChain h]
    change (tag _).nodes.length ≤ _
    rw [tagSize]
    have := T.nonempty
    unfold lengthen
    split <;> omega
  have := mixedSize ht h b hd
  omega

theorem pureSize (_ht : after hit E₀ T) (h : Pure T) (d : Nat) :
    (code false d T).n = T.n := by
  rw [pureChain h]
  change (tag (T.n-1)).nodes.length = _
  rw [tagSize]
  have := T.nonempty
  omega

theorem strict (_ht : after hit E₀ T) {b : Bool} (h : b = true ∨ ¬ Pure T)
    {d e : Nat} (lt : d < e) : (code b d T).n < (code b e T).n := by
  change amt (encode b d (view (top T))) < amt (encode b e (view (top T)))
  have col := viewColour T
  cases hv : view (top T) with
  | zero k =>
    rw [hv] at col
    have hb := h.resolve_right (fun no => no (col.mp rfl))
    simp [amt,encode,lengthen,hb,tagSize,lt]
  | one xs =>
    rw [amount,amount,pad,pad]
    split <;> omega

end TreeThree.EChain
