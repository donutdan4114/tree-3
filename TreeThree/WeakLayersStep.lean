import TreeThree.WeakLayersRec

/-! The three possible first moves either charge one line, shorten
the second layer, or leave only lines and finitely many points. -/
namespace TreeThree.WeakLayers
open TreeResearch

variable {d l b e i r t a c : Nat} {k : Option Nat} {xs : List Move}


theorem Rows.tail {x : Move} (h : Rows d k l (x::xs)) : Rows (d+1) k l xs :=
  ⟨⟨h.1.1.2.2,fun _ m => h.1.2 _ (.tail _ m)⟩,fun _ m => h.2 _ (.tail _ m)⟩

private def shrink (i : Nat) : Move → Move
  | .line j v => .line (if j < i then j else j-1) v
  | .point x => .point x

private def other (i : Nat) : Move → Bool
  | .line j _ => decide (j ≠ i)
  | .point _ => true

private theorem afterLine (h : Rows d k (l+1) xs) (free : ∀ x ∈ xs, other i x = true)
    (il : i < l+1) : Rows d k l (xs.map (shrink i)) := by
  induction xs generalizing d with
  | nil => exact ⟨⟨trivial,by simp⟩,by simp⟩
  | cons x xs ih =>
    have tail := ih h.tail (fun _ m => free _ (.tail _ m))
    have move := h.1.2 x (.head _)
    have first := free x (.head _)
    have lim : allowed l (shrink i x) := by
      cases x with
      | point => exact move
      | line j v =>
        simp only [other,decide_eq_true_eq,allowed,shrink] at move first ⊢
        split <;> omega
    have keep : cut k (shrink i x) := by
      cases x with
      | point => exact h.2 _ (.head _)
      | line => trivial
    rw [List.map_cons]
    refine ⟨⟨⟨?_,?_,tail.1.1⟩,?_⟩,?_⟩
    · have eq : cost (shrink i x) = cost x := by cases x <;> rfl
      rw [eq]
      exact h.1.1.1
    · intro y m bad
      obtain ⟨z,n,rfl⟩ := List.mem_map.mp m
      apply h.1.1.2.1 z n
      have last := free z (.tail _ n)
      cases x <;> cases z <;> simp only [shrink,below,other,decide_eq_true_eq] at bad first last ⊢
      · exact bad
      split at bad <;> split at bad <;> omega
    · intro y m
      rcases List.mem_cons.mp m with rfl|m
      · exact lim
      exact tail.1.2 _ m
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact keep
    exact tail.2 _ m

theorem lineFirst (h : Rows d k (l+1) (.line i r :: xs)) :
    ∃ ys, Rows (2*d-1) k l ys ∧ d+xs.length+1 ≤ 2*d-1+ys.length := by
  have fit : 2+r ≤ d := h.1.1.1
  let bad := (List.range r).map (Move.line i)
  have bounded : bad.length ≤ d-2 := by
    rw [show bad.length=r from by simp [bad]]; omega
  have delete (x) (m : x ∈ xs) (no : other i x = false) : x ∈ bad := by
    cases x with
    | point => contradiction
    | line j v =>
      have eq : j = i := by simpa [other] using no
      subst j
      have lt : v < r := Nat.lt_of_not_ge (fun e => h.1.1.2.1 _ m ⟨rfl,e⟩)
      exact List.mem_map.mpr ⟨v,List.mem_range.mpr lt,rfl⟩
  obtain ⟨ys,leg,len,inside⟩ := remove h.1.1.2.2 (other i) bad delete bounded
  rw [show d+1+(d-2)=2*d-1 by omega] at leg
  have sub : Rows (2*d-1) k (l+1) ys :=
    ⟨⟨leg,fun y m => h.tail.1.2 _ (inside y m).1⟩,fun y m => h.tail.2 _ (inside y m).1⟩
  exact ⟨_,afterLine sub (fun y m => (inside y m).2) (h.1.2 _ (.head _)),by rw [List.length_map]; omega⟩

private def lowRow (b : Nat) : Move → Bool
  | .point (a,i,_) => decide (a=0 ∨ i<b)
  | .line _ _ => true

theorem oneFirst (h : Rows d k l (.point (1,b,c)::xs)) :
    ∃ ys, Rows (d+1+strip k b (d-1-2*b)) (some b) l ys ∧
      xs.length ≤ ys.length + strip k b (d-1-2*b) := by
  have fit : 1+b+c ≤ d := h.1.1.1
  have delete (x) (m : x ∈ xs) (no : lowRow b x = false) :
      x ∈ points 1 k b (d-1-2*b) := by
    cases x with
    | line => contradiction
    | point x =>
      obtain ⟨a,i,j⟩ := x
      have ord : i ≤ j ∧ a ≤ 1 := h.tail.1.2 _ m
      simp only [lowRow,decide_eq_false_iff_not] at no
      have eq : a=1 := by omega
      subst a
      have bad : ¬(1 ≤ 1 ∧ b ≤ i ∧ c ≤ j) := h.1.1.2.1 _ m
      exact inPoints 1 (h.tail.2 _ m rfl) (by omega) ord.1 (by omega)
  obtain ⟨ys,leg,len,inside⟩ := remove h.1.1.2.2 (lowRow b) _ delete
    (Nat.le_of_eq (count 1 k b (d-1-2*b)))
  refine ⟨ys,⟨⟨leg,fun y m => h.tail.1.2 _ (inside y m).1⟩,?_⟩,len⟩
  intro y m
  have ok := (inside y m).2
  cases y with
  | line => trivial
  | point x =>
    obtain ⟨a,i,j⟩ := x
    simp only [lowRow,decide_eq_true_eq] at ok
    change a=1 → i<b
    omega

private def lowArm (b : Nat) : Move → Bool
  | .point (_,i,_) => decide (i<b)
  | .line _ _ => true

theorem zeroFirst (h : Rows d k l (.point (0,b,c)::xs)) : d+xs.length+2 ≤ zeroCap d k l b := by
  have fit : 0+b+c ≤ d := h.1.1.1
  let bad := points 0 none b (d-2*b) ++ points 1 k b (d-2*b)
  have charged : bad.length ≤ charge k d b := by
    unfold bad charge
    rw [List.length_append,count,count]
    exact Nat.le_refl _
  have delete (x) (m : x ∈ xs) (no : lowArm b x = false) : x ∈ bad := by
    cases x with
    | line => contradiction
    | point x =>
      obtain ⟨a,i,j⟩ := x
      have ord : i ≤ j ∧ a ≤ 1 := h.tail.1.2 _ m
      simp only [lowArm,decide_eq_false_iff_not] at no
      have absent : ¬(0 ≤ a ∧ b ≤ i ∧ c ≤ j) := h.1.1.2.1 _ m
      rcases (by omega : a=0 ∨ a=1) with rfl|rfl
      · exact List.mem_append_left _ (inPoints _ (by trivial : restricted none i)
          (by omega) ord.1 (by omega))
      exact List.mem_append_right _ (inPoints _ (h.tail.2 _ m rfl)
        (by omega) ord.1 (by omega))
  obtain ⟨ys,leg,len,inside⟩ := remove h.1.1.2.2 (lowArm b) bad delete charged
  have sub : Rows (d+1+charge k d b) k l ys :=
    ⟨⟨leg,fun y m => h.tail.1.2 _ (inside y m).1⟩,fun y m => h.tail.2 _ (inside y m).1⟩
  have small : ∀ x ∈ ys, Narrow b x := by
    intro x m
    have ok := (inside x m).2
    cases x with
    | line => trivial
    | point p =>
      obtain ⟨a,i,j⟩ := p
      change i < b
      exact of_decide_eq_true ok
  have bound := lines sub small
  rw [show d+1+charge k d b+1=d+2+charge k d b by omega] at bound
  unfold zeroCap
  omega

#print axioms lineFirst
#print axioms oneFirst
#print axioms zeroFirst
end TreeThree.WeakLayers
