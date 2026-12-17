import MultiOrder
import DecimalReduction

/-! The q-colour global colour-removal theorem (Claude, independent track).
For every `r`, after the opening move of TREE(r+3) there remain `r+2` colours; the colour
`C` whose first pure tree comes last is moved to the designated colour, and

  TREE (r+3) + 1 = W r + peak (W r) (one-colour trees),

where `W r = 2 + peak 2 (trees not purely of colour C)`. -/
namespace MultiGlobal
open TreeResearch StandardTree GlobalExchange MultiOrder

private theorem memberSize {t q} {xs : List (Tree q)} (valid : TreeLegal t xs) :
    ∀ x∈xs, x.n≤t+xs.length := by
  induction xs generalizing t with
  | nil => simp
  | cons T ts ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · have := valid.1; simp; omega
    · have := ih valid.2.2 _ mem; simp; omega

/-- Doubling: an oversized survivor that is not purely `C` supplies `t+|pre|` further
non-pure-`C` moves (prunings that keep one vertex of a colour other than `C`). -/
theorem doubling {q t : Nat} (C : Fin q) {pre : List (Tree q)} (valid : TreeLegal t pre)
    (allowed : Permit (fun x => ¬Only C x) pre) {S : Tree q} (mark : ¬Only C S)
    (survives : ∀ x∈pre, ¬Nonempty (Embedding x S)) (big : t+pre.length≤S.n) :
    2*(t+pre.length)≤t+peak t (fun x : Tree q => ¬Only C x) := by
  classical
  obtain ⟨v,hv⟩ := Classical.not_forall.mp mark
  obtain ⟨xs,play,len,all⟩ := MarkedPruning.descending (c := S.colour v) ⟨v,rfl⟩ _ big
  have ok := DecimalExchange.join valid play (by
    intro x hx y hy; rintro ⟨g⟩; obtain ⟨f⟩ := (all y hy).2.2
    exact survives x hx ⟨f.comp g⟩)
  have bound := (peakSpec t (fun x : Tree q => ¬Only C x)).2 (pre++xs) ok (by
    intro x hx
    rcases List.mem_append.mp hx with a|b
    · exact allowed x a
    · obtain ⟨u,hu⟩ := (all x b).2.1
      intro m
      exact hv (hu.symm.trans (m u)))
  simp only [List.length_append,len] at bound
  omega

theorem oversized {r : Nat} {pre : List (Tree (r+2))} {y S : Tree (r+2)} {rest : List (Tree (r+2))}
    (valid : TreeLegal 2 (pre++y::rest)) (allowed : Permit (fun T => ¬Only (designated r) T) pre)
    (pures : ∀ k, k≠designated r → ∃ p∈pre, Only k p) (pureY : Only (designated r) y)
    (late : S∈rest) (mark : ¬Only (designated r) S) (big : 2+pre.length<S.n) :
    2+(pre++y::rest).length≤W r+peak (W r) (fun _ : Tree 1 => True) := by
  classical
  let C := designated r
  let j := 2+pre.length
  let J := max 64 j
  have large : 64≤J := Nat.le_max_left ..
  have upper : j≤J := Nat.le_max_right ..
  obtain ⟨prior,post,cross⟩ := splitLegal valid
  have dbl := doubling C prior allowed mark
    (fun x hx => cross x hx _ (List.mem_cons_of_mem _ late)) (Nat.le_of_lt big)
  have doubled : 2*j≤W r := by unfold W; dsimp [j]; exact dbl
  have count := colourCount C pre pures
  have colours : r+2≤J := by dsimp [J,j]; omega
  have fund := MultiOrder.large r
  have mag := DecimalReduction.magnitude
  have pay : 2*J≤W r := by dsimp [J]; omega
  let p (k : Fin (r+2)) : Tree (r+2) := if h : k=C then y else (pures k h).choose
  have pureOnly : ∀ k, Only k (p k) := by
    intro k
    dsimp only [p]
    split
    · next h => exact fun v => (pureY v).trans h.symm
    · next h => exact (pures k h).choose_spec.2
  have pure : ∀ k v, (p k).colour v=k := fun k v => pureOnly k v
  have dims : ∀ k, (p k).n≤J := by
    intro k
    by_cases h : k=C
    · simp only [p,dif_pos h]; exact Nat.le_trans post.1 upper
    · simp only [p,dif_neg h]
      exact Nat.le_trans (memberSize prior _ (pures k h).choose_spec.1) upper
  have avoids : ∀ T∈rest, ∀ k, ¬Nonempty (Embedding (p k) T) := by
    intro T ht k
    by_cases h : k=C
    · simp only [p,dif_pos h]; exact post.2.1 T ht
    · simp only [p,dif_neg h]
      exact cross _ (pures k h).choose_spec.1 T (List.mem_cons_of_mem _ ht)
  have target := MultiWarmup.pays (q := r+2) (j := j) (e := W r-(1+MultiCode.ar J+4)) large upper colours
    (by dsimp [MultiCode.ar]; omega)
  obtain ⟨rs,legal,clock,witness⟩ := MultiWarmup.warmupTo large pay target
  obtain ⟨ys,ok,len,omits⟩ := MultiWarmup.replay large p pure dims rest post.2.2 avoids
  have combined := DecimalExchange.join legal (relax ok clock) (by
    intro a ha b hb cmp
    obtain ⟨f⟩ := witness a ha
    obtain ⟨g⟩ := cmp
    exact omits b hb ⟨g.comp f⟩)
  have cap := (peakSpec (W r) (fun _ : Tree 1 => True)).2 _ combined (fun _ _ => trivial)
  have qpos : 1≤MultiWarmup.multiplier (r+2) J := Nat.pow_pos (by dsimp [MultiCode.ar]; omega)
  have c1 := Nat.mul_le_mul_right (j+2) qpos
  have c2 := Nat.mul_le_mul_right rest.length qpos
  simp only [Nat.one_mul] at c1 c2
  simp only [List.length_append,List.length_cons] at cap ⊢
  dsimp [j] at c1 clock
  omega

theorem global (r : Nat) : StandardTree.TREE (r+3)+1=W r+peak (W r) (fun _ : Tree 1 => True) := by
  apply Nat.le_antisymm _ (protect r)
  rw [OpeningEquivalence.exactOpening (r+2)]
  obtain ⟨⟨xs,legal,_,count⟩,_⟩ := peakSpec 2 (fun _ : Tree (r+2) => True)
  obtain ⟨ys,valid,len,kind⟩ := orientation (designated r) xs legal
  suffices h : 2+ys.length≤W r+peak (W r) (fun _ : Tree 1 => True) by omega
  rcases kind with all|⟨pre,y,rest,rfl,allowed,pures,pureY⟩
  · have cap := (peakSpec 2 (fun T : Tree (r+2) => ¬Only (designated r) T)).2 ys valid all
    unfold W; omega
  · classical
    by_cases cheap : ∀ S∈rest, ¬Only (designated r) S → S.n≤2+pre.length
    · have cap := affordableHistory (fun _ : Tree (r+2) => True) (Only (designated r)) (ideal (designated r))
        pre (y::rest) valid (fun _ _ => trivial) allowed (by
          intro T ht nm
          rcases List.mem_cons.mp ht with rfl|h
          · exact (nm pureY).elim
          · exact cheap T h nm)
      rw [outside,purePeak] at cap
      unfold W; omega
    · obtain ⟨S,h⟩ := Classical.not_forall.mp cheap
      obtain ⟨late,h⟩ := Classical.not_imp.mp h
      obtain ⟨m,b⟩ := Classical.not_imp.mp h
      exact oversized valid allowed pures pureY late m (by omega)

#print axioms doubling
#print axioms oversized
#print axioms global
end MultiGlobal
