import TreeThree.Fixed

/-!
Ignoring the side leaf of a fork turns that fork into a unary step.
Conversely, extending unary runs preserves the original comb as an embedding.
-/
namespace TreeThree.Merge
open TreeResearch CombLevels
open CombReplay (word suffix ones fits)

private def pack : List Nat → List Nat
  | [] => []
  | a::xs => word a xs

private theorem front (a : Nat) {xs : List Nat} (hne : xs ≠ []) :
    pack (a::xs) = (List.replicate a 1 ++ [2]) ++ pack xs := by
  cases xs with
  | nil => contradiction
  | cons b ys => simp [pack,word,suffix,ones]

private theorem natMerge (pre : List Nat) (i j : Nat) (post : List Nat) :
    CombFrontier.native (pack (pre ++ (i+1+j)::post))
      (pack (pre ++ i::j::post)) = true := by
  induction pre with
  | nil =>
    change CombFrontier.native (List.replicate (i+1+j) 1 ++ suffix post)
      (List.replicate i 1 ++ 2::word j post) = true
    rw [show i+1+j = i+(j+1) by omega,List.replicate_add,List.append_assoc,
      CombFrontier.cancel,List.replicate_succ,List.cons_append,← CombFrontier.greedy_exact]
    have ref : fits post post := by
      induction post with
      | nil => trivial
      | cons x xs h => exact ⟨Nat.le_refl _,h⟩
    simpa only [CombFrontier.greedy, if_pos (by decide : 1 ≤ 2)]
      using CombReplay.runsGraft (Nat.le_refl j) ref
  | cons a pre ih =>
    rw [List.cons_append,List.cons_append,front a (by simp),front a (by simp),
      CombFrontier.cancel]
    exact ih

theorem enter {x y : Word}
    (h : ∃ (pre : List Nat) (i j : Nat) (post : List Nat),
      coords y = pre ++ i::j::post ∧ fits (coords x) (pre ++ (i+1+j)::post)) :
    Nonempty (TreeResearch.Embedding (tree x) (tree y)) := by
  obtain ⟨pre,i,j,post,eq,hfit⟩ := h
  obtain ⟨a,xs,mid⟩ : ∃ a xs, pre ++ (i+1+j)::post = a::xs := by
    cases pre with
    | nil => exact ⟨_,_,rfl⟩
    | cons b bs => exact ⟨_,_,rfl⟩
  rw [mid] at hfit
  apply FinalLines.comp (t:=tree ⟨a,xs⟩)
  · rw [native,← CombFrontier.greedy_exact]
    exact CombReplay.runsGraft hfit.1 hfit.2
  · rw [native]
    change CombFrontier.native (pack (a::xs)) (pack (coords y)) = true
    rw [←mid,eq]
    exact natMerge pre i j post

theorem extend {x : Word} (small : (coords x).sum ≤ 2) :
    ∃ a : Word, forks a = forks x ∧ (coords a).sum = 2 ∧
      Nonempty (TreeResearch.Embedding (tree x) (tree a)) := by
  rw [coords,List.sum_cons] at small
  refine ⟨⟨2 - x.runs.sum,x.runs⟩,rfl,?_,(coordOrder (s:=x) (t:=⟨2 - x.runs.sum,x.runs⟩) rfl).mpr ?_⟩
  · simp only [coords,List.sum_cons]; omega
  · refine ⟨?_,?_⟩
    · change x.initial ≤ 2 - x.runs.sum
      omega
    · change fits x.runs x.runs
      generalize x.runs = xs
      induction xs with
      | nil => trivial
      | cons a xs ih => exact ⟨Nat.le_refl _,ih⟩

#print axioms enter
#print axioms extend
end TreeThree.Merge
