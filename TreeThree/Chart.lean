import TreeThree.Deficit
import TreeThree.CombUpper

/-!
Classify a suffix after a cut in an arbitrary fixed layer. Long runs become
free coordinates. The mask retains the positions and all short runs. The
refined classification counts only the full-dimensional masks actually used
outside the cut layer and charges deficient coordinates inside that layer.
-/

namespace TreeThree.Chart
open TreeResearch CombLevels StandardTree
open CombChart (view viewRep label Q mask labelInj labelBound)
open CombReplay (fits)
open Classes (Cell room below play fitsRoom)
open FinalLines (E comp)
open FinalReserve (Alive)

private theorem sum_bound (s : Word) : (coords s).sum ≤ weight s := by
  simp only [coords,weight,List.sum_cons]
  omega

private theorem high_bound (j : Nat) (xs : List Nat) : (high j xs).sum ≤ xs.sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    by_cases h : j < x <;> simp [high,h] at ih ⊢ <;> omega

private theorem skip_small {us vs : List Nat} {j : Nat} (cap : ∀ a ∈ us, a ≤ j)
    (enough : us.length ≤ (high j vs).length) : NativeWQO.Sub (· ≤ ·) us vs := by
  induction vs generalizing us with
  | nil => cases us with
    | nil => exact .nil
    | cons => simp [high] at enough
  | cons v vs ih =>
    cases us with
    | nil => exact NativeWQO.nilSub _
    | cons u us =>
      by_cases hv : j < v
      · refine .take ((cap u (by simp)).trans hv.le) (ih (fun a ha =>
          cap a (List.mem_cons_of_mem _ ha)) ?_)
        simpa [high,hv] using enough
      · exact .skip (ih cap (by simpa [high,hv] using enough))

private theorem thin {s t : Word} {j : Nat} (cap : weight s ≤ j)
    (avoid : ¬ E (tree s) (tree t)) : (high j (coords t)).length ≤ forks s := by
  apply Nat.le_of_not_gt
  intro enough
  apply avoid
  exact subRuns (skip_small (j:=j) (fun x hx =>
    (CombChart.coordCost s x hx).trans cap) enough)

private def vector (j m : Nat) (s : Word) :=
  let v := high j (coords s)
  v ++ List.replicate (m - v.length) 0

private theorem dim {j m : Nat} {s : Word} (h : (high j (coords s)).length ≤ m) :
    (vector j m s).length = m := by
  simp only [vector, List.length_append, List.length_replicate]
  omega

private theorem fee (j m : Nat) (s : Word) : (vector j m s).sum ≤ weight s := by
  simpa [vector] using (high_bound j (coords s)).trans (sum_bound s)

private theorem mask_len {j : Nat} {xs ys : List Nat} (eq : mask j xs = mask j ys) :
    (high j xs).length = (high j ys).length := by
  have formula (us : List Nat) : (high j us).length = ((mask j us).filter (· == 0)).length := by
    induction us with
    | nil => rfl
    | cons a us ih =>
      by_cases h : j < a <;> simp [high,mask,h] at ih ⊢ <;> omega
  rw [formula, formula, eq]

private theorem unpad {xs ys a b : List Nat} (len : xs.length = ys.length)
    (h : fits (xs ++ a) (ys ++ b)) : fits xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [fits]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      exact ⟨h.1, ih (Nat.succ.inj len) h.2⟩

private theorem read {s t : Word} {j m n : Nat} (eq : label j s = label j t)
    (h : fits (vector j m s) (vector j n t)) : E (tree s) (tree t) := by
  have masks := labelInj eq
  have len := congrArg List.length masks
  simp [mask,coords] at len
  exact (coordOrder len).mpr (CombChart.maskReconstruct masks
    (unpad (mask_len masks) h))

private theorem code_history {d m k l : Nat} {xs : List (Tree 1)}
    (ok : TreeLegal d xs) (code : Word → Cell)
    (rep : ∀ x ∈ xs, Represents x (view x))
    (allowed : ∀ x ∈ xs, room m k l (code (view x)))
    (cheap : ∀ x ∈ xs, Classes.cost (code (view x)) ≤ weight (view x))
    (reflects : ∀ x ∈ xs, ∀ y ∈ xs, below (code (view x)) (code (view y)) →
      E (tree (view x)) (tree (view y))) :
    ∃ ys, play d ys ∧ fitsRoom m k l ys ∧ ys.length = xs.length := by
  let f (x : Tree 1) := code (view x)
  refine ⟨xs.map f,?_,?_,List.length_map f⟩
  · induction xs generalizing d with
    | nil => trivial
    | cons x xs ih =>
      have rx := rep x (by simp)
      refine ⟨(cheap x (by simp)).trans (rx.1 ▸ ok.1),?_,?_⟩
      · intro v hv cmp
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
        have mem := List.mem_cons_of_mem x hy
        exact ok.2.1 y hy (comp rx.2.1 (comp (reflects x (by simp) y mem cmp) (rep y mem).2.2))
      · exact ih ok.2.2 (fun y hy => rep y (List.mem_cons_of_mem _ hy))
          (fun y hy => allowed y (List.mem_cons_of_mem _ hy))
          (fun y hy => cheap y (List.mem_cons_of_mem _ hy))
          (fun y hy z hz => reflects y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz))
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact allowed x hx

private theorem read_view {T : Tree 1} {r : Nat} (h : Fixed.atLeast r T) :
    Represents T (view T) ∧ r ≤ forks (view T) := by
  obtain ⟨s,rep,ge⟩ := h
  have actual := viewRep (T:=T) ⟨s,rep⟩
  exact ⟨actual,ge.trans (forkMono (comp rep.2.2 actual.2.1))⟩

/-- The whole suffix uses at most Q labels, each carrying r coordinates. -/
theorem early {r u j : Nat} (_hr : 3 ≤ r) {cut : Tree 1} {xs : List (Tree 1)}
    (h : TreeLegal j (cut::xs)) (low : Fixed.layer r cut)
    (all : Permit (Fixed.atLeast r) xs) (width : ∀ T ∈ xs, forks (view T) < u) :
    ∃ ys, Classes.play (j+1) ys ∧ Classes.fitsRoom r (Q u j) 0 ys ∧
      ys.length = xs.length := by
  obtain ⟨s,rs,fs⟩ := low
  have rep := fun T hT => (read_view (all T hT)).1
  refine code_history h.2.2 (fun w => ⟨label j w, vector j r w⟩) rep ?_
    (fun T _ => fee j r (view T)) (fun _ _ _ _ cmp => read cmp.1 cmp.2)
  intro T hT
  refine Or.inl ⟨dim ?_, labelBound (width T hT)⟩
  rw [← fs]
  exact thin (rs.1 ▸ h.1) (fun e => h.2.1 T hT (comp rs.2.1 (comp e (rep T hT).2.2)))

open Classes (defect defect_ok defect_reflect)

/-- Only the larger layers using all r long coordinates need new names. -/
private def selected (r j : Nat) (w : Word) : Option Nat :=
  if r < forks w ∧ (high j (coords w)).length = r then some (label j w) else none

private def code (s : Word) (r j : Nat) (ids : List Nat) (w : Word) : Cell :=
  if forks w = r then defect (coords s) (coords w)
  else if (high j (coords w)).length = r then
    ⟨j + ids.idxOf (label j w), vector j r w⟩
  else ⟨label j w, vector j (r-1) w⟩

private inductive Kind (s : Word) (r j : Nat) (ids : List Nat) (w : Word) : Cell → Prop
  | low (len : (coords s).length = (coords w).length)
      (fail : ¬fits (coords s) (coords w))
      (small : (defect (coords s) (coords w)).id < j)
      (width : (defect (coords s) (coords w)).vec.length = r) :
      Kind s r j ids w (defect (coords s) (coords w))
  | full (mem : label j w ∈ ids) (width : (vector j r w).length = r) :
      Kind s r j ids w ⟨j + ids.idxOf (label j w), vector j r w⟩
  | short (width : (vector j (r-1) w).length + 1 = r) :
      Kind s r j ids w ⟨label j w, vector j (r-1) w⟩

private theorem classify {s w : Word} {r j : Nat} {ids : List Nat}
    (hr : 3 ≤ r) (fr : forks s = r) (cap : weight s ≤ j)
    (ge : r ≤ forks w) (avoid : ¬E (tree s) (tree w))
    (used : ∀ a, selected r j w = some a → a ∈ ids) :
    Kind s r j ids w (code s r j ids w) := by
  unfold code
  by_cases eq : forks w = r
  · rw [if_pos eq]
    have len : (coords s).length = (coords w).length :=
      congrArg Nat.succ (fr.trans eq.symm)
    have fail : ¬fits (coords s) (coords w) :=
      fun cmp => avoid ((coordOrder (fr.trans eq.symm)).mpr cmp)
    obtain ⟨sm,d,_⟩ := defect_ok len fail
    have size : (coords s).length = r+1 := congrArg Nat.succ fr
    exact .low len fail (Nat.lt_of_lt_of_le sm ((sum_bound s).trans cap)) (by omega)
  · rw [if_neg eq]
    have lim := thin cap avoid
    split
    · next top =>
      have gt : r < forks w := by omega
      exact .full (used _ (by simp [selected,gt,top])) (dim top.le)
    · next lower =>
      have smaller : (high j (coords w)).length ≤ r-1 := by omega
      exact .short (by rw [dim smaller]; omega)

private theorem fits_length {a b : List Nat} (h : fits a b) : a.length = b.length := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [fits]
  | cons x a ih =>
    cases b with
    | nil => contradiction
    | cons y b => exact congrArg Nat.succ (ih h.2)

private theorem reflect {s w t : Word} {r j : Nat} {ids : List Nat} {c d : Cell}
    (a : Kind s r j ids w c) (b : Kind s r j ids t d) (cmp : below c d) :
    E (tree w) (tree t) := by
  have same := fits_length cmp.2
  have tag := cmp.1
  cases a <;> cases b <;> try dsimp only at same tag
  case low.low lx fx _ _ ly fy _ _ =>
    have eq : forks w = forks t := Nat.succ.inj (lx.symm.trans ly)
    exact (coordOrder eq).mpr (defect_reflect lx ly fx fy cmp)
  case full.full mx _ my _ =>
    exact read (FinalCover.injIdx mx my (Nat.add_left_cancel tag)) cmp.2
  case short.short => exact read tag cmp.2
  all_goals omega

private theorem valid {s w : Word} {r u j : Nat} {ids : List Nat} {c : Cell}
    (a : Kind s r j ids w c) (width : forks w < u) :
    room r (j+ids.length) (Q u j) c ∧ Classes.cost c ≤ weight w := by
  cases a with
  | low len fail sm dim =>
    exact ⟨Or.inl ⟨dim, Nat.lt_of_lt_of_le sm (Nat.le_add_right _ _)⟩,
      (defect_ok len fail).2.2.trans (sum_bound w)⟩
  | full mem dim =>
    exact ⟨Or.inl ⟨dim, Nat.add_lt_add_left (List.idxOf_lt_length mem) j⟩, fee ..⟩
  | short dim => exact ⟨Or.inr ⟨dim, labelBound width⟩, fee ..⟩

/-- The refined suffix uses at most j full-dimensional classes for the
cut layer, one for each distinct fully occupied external mask, and at
most Q lower-dimensional classes. Each external mask has a live witness. -/
theorem late {r u j : Nat} (hr : 3 ≤ r) {cut : Tree 1} {xs : List (Tree 1)}
    (h : TreeLegal j (cut::xs)) (low : Fixed.layer r cut)
    (all : Permit (Fixed.atLeast r) xs) (width : ∀ T ∈ xs, forks (view T) < u)
    {pre : List (Tree 1)} (live : ∀ T ∈ xs, FinalReserve.Alive pre T) :
    ∃ ids : List Nat, ids.Nodup ∧ ids.length ≤ Q u j ∧
      (∀ a ∈ ids, ∃ t : Word, r+1 ≤ forks t ∧ forks t < u ∧ a = label j t ∧
        (∃ x ∈ coords t, j < x) ∧ FinalReserve.Alive pre (tree t)) ∧
      ∃ ys, Classes.play (j+1) ys ∧ Classes.fitsRoom r (j+ids.length) (Q u j) ys ∧
        ys.length = xs.length := by
  obtain ⟨s,rs,fs⟩ := low
  let pick (T : Tree 1) := selected r j (view T)
  let ids := CombLate.collect pick xs
  have nd : ids.Nodup := CombLate.distinct pick xs
  have rep := fun T hT => (read_view (all T hT)).1
  have kind (T) (hT : T ∈ xs) :
      Kind s r j ids (view T) (code s r j ids (view T)) :=
    classify hr fs (rs.1 ▸ h.1) (read_view (all T hT)).2
      (fun e => h.2.1 T hT (comp rs.2.1 (comp e (rep T hT).2.2)))
      (fun _ eq => CombLate.collection.mpr ⟨T,hT,eq⟩)
  have witness (a) (ha : a ∈ ids) :
      ∃ t : Word, r+1 ≤ forks t ∧ forks t < u ∧ a = label j t ∧
        (∃ x ∈ coords t, j < x) ∧ Alive pre (tree t) := by
    obtain ⟨T,hT,sel⟩ := CombLate.collection.mp ha
    unfold pick selected at sel
    split at sel
    · next full =>
      refine ⟨view T, full.1, width T hT, (Option.some.inj sel).symm, ?_,
        FinalReserve.smallerAlive (live T hT) (rep T hT).2.2⟩
      cases eq : high j (coords (view T)) with
      | nil => have := full.2; rw [eq,List.length_nil] at this; omega
      | cons x rest =>
        have hx : x ∈ high j (coords (view T)) := by simp [eq]
        obtain ⟨mem,gt⟩ := List.mem_filter.mp hx
        exact ⟨x,mem,of_decide_eq_true gt⟩
    · contradiction
  refine ⟨ids,nd,?_,witness,?_⟩
  · have bound := CombLate.lengthCover nd (List.range (Q u j)) (by
      intro a ha
      obtain ⟨w,_,small,rfl,_⟩ := witness a ha
      exact List.mem_range.mpr (labelBound small))
    simpa using bound
  · exact code_history h.2.2 (code s r j ids) rep
      (fun T hT => (valid (kind T hT) (width T hT)).1)
      (fun T hT => (valid (kind T hT) (width T hT)).2)
      (fun T hT U hU => reflect (kind T hT) (kind U hU))

#print axioms early
#print axioms late
end TreeThree.Chart
