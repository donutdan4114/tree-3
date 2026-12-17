import ColourOrder
import DecimalReduction
namespace GlobalColour
open TreeResearch FundingShapes FundingTail GlobalExchange ColourOrder
private theorem memberSize {t q} {xs : List (Tree q)} (valid : TreeLegal t xs) :
    ∀ x∈xs, x.n≤t+xs.length := by
  induction xs generalizing t with
  | nil => simp
  | cons T ts ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · have := valid.1; simp; omega
    · have := ih valid.2.2 _ mem; simp; omega

theorem oversized {pre : List (Tree 2)} {y S : Tree 2} {rest : List (Tree 2)}
    (valid : TreeLegal 2 (pre++y::rest)) (allowed : StandardTree.Permit hasB pre)
    {P : Tree 2} (before : P∈pre) (pureP : Only B P) (pureY : Only C y)
    (late : S∈rest) (mark : hasB S) (big : 2+pre.length<S.n) :
    2+(pre++y::rest).length≤W+peak W (fun _ : Tree 1 => True) := by
  let j := 2+pre.length
  let J := max 64 j
  have large : 64≤J := Nat.le_max_left ..
  have upper : j≤J := Nat.le_max_right ..
  obtain ⟨prior,post,cross⟩ := splitLegal valid
  have dbl := MarkedPruning.doubleClock (fun _ : Tree 2 => True) B
    (fun _ _ _ _ => trivial) prior (fun x hx => ⟨trivial,allowed x hx⟩) trivial mark
    (fun x hx => cross x hx _ (List.mem_cons_of_mem _ late)) (Nat.le_of_lt big)
  have inkEq : (fun x : Tree 2 => True ∧ MarkedPruning.Contains B x)=hasB := by
    funext x; apply propext; exact ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩
  rw [inkEq] at dbl
  have doubled : 2*j≤W := dbl
  have fund := Funding.funded
  have mag := DecimalReduction.magnitude
  have pay : 2*J≤W := by dsimp [J]; omega
  let p (k : Fin 2) := if k=B then P else y
  have pure : ∀ k i, (p k).colour i=k := by
    intro k
    rcases eitherColour k with rfl|rfl
    · simpa [p] using pureP
    · simpa [p,show C≠B by decide] using pureY
  have dims : ∀ k, (p k).n≤J := by
    intro k
    by_cases h : k=B
    · simpa [p,h] using Nat.le_trans (memberSize prior P before) upper
    · simpa [p,h] using Nat.le_trans post.1 upper
  have avoids : ∀ T∈rest, ∀ k, ¬Nonempty (Embedding (p k) T) := by
    intro T ht k
    by_cases h : k=B
    · simpa [p,h] using cross P before T (List.mem_cons_of_mem _ ht)
    · simpa [p,h] using post.2.1 T ht
  obtain ⟨rs,legal,clock,witness⟩ := ColourWarmup.warmup large upper pay
  obtain ⟨ys,ok,count,omits⟩ := ColourWarmup.replay large p pure dims rest post.2.2 avoids
  have combined := DecimalExchange.join legal (relax ok clock) (by
    intro a ha b hb cmp
    obtain ⟨f⟩ := witness a ha
    obtain ⟨g⟩ := cmp
    exact omits b hb ⟨g.comp f⟩)
  have cap := (peakSpec W (fun _ : Tree 1 => True)).2 _ combined (fun _ _ => trivial)
  have qpos : 1≤ColourWarmup.multiplier J := Nat.pow_pos (by dsimp [PairCode.ar]; omega)
  have c1 := Nat.mul_le_mul_right (j+2) qpos
  have c2 := Nat.mul_le_mul_right rest.length qpos
  simp only [Nat.one_mul] at c1 c2
  simp only [List.length_append,List.length_cons] at cap ⊢
  dsimp [j] at c1
  omega

theorem global : StandardTree.TREE 3+1=W+peak W (fun _ : Tree 1 => True) := by
  apply Nat.le_antisymm _ (protect _)
  rw [OpeningEquivalence.exactOpening 2]
  obtain ⟨⟨xs,legal,_,count⟩,_⟩ := peakSpec 2 (fun _ : Tree 2 => True)
  obtain ⟨ys,valid,len,kind⟩ := orientation xs legal
  suffices h : 2+ys.length≤W+peak W (fun _ : Tree 1 => True) by omega
  rcases kind with all|⟨pre,y,rest,rfl,allowed,⟨P,hP,pureP⟩,pureY⟩
  · have cap := (peakSpec 2 hasB).2 ys valid all
    unfold W; omega
  · classical
    by_cases cheap : ∀ S∈rest, ¬Only C S → S.n≤2+pre.length
    · have cap := affordableHistory (fun _ : Tree 2 => True) (Only C) ideal pre (y::rest)
        valid (fun _ _ => trivial) (fun x h => marked.mpr (allowed x h)) (by
          intro T ht nm
          rcases List.mem_cons.mp ht with rfl|h
          · exact (nm pureY).elim
          · exact cheap T h nm)
      rw [outside,purePeak] at cap
      unfold W; omega
    · obtain ⟨S,h⟩ := Classical.not_forall.mp cheap
      obtain ⟨late,h⟩ := Classical.not_imp.mp h
      obtain ⟨m,b⟩ := Classical.not_imp.mp h
      exact oversized valid allowed hP pureP pureY late (marked.mp m) (by omega)
#print axioms global
end GlobalColour
