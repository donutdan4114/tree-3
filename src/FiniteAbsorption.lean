import FiniteFunding
import FiniteWarmup
import DecimalReduction

namespace FiniteAbsorption
open TreeResearch StandardTree GlobalExchange FiniteCut

private theorem memberSize {t q} {xs : List (Tree q)} (valid : TreeLegal t xs) :
    ∀ x∈xs, x.n≤t+xs.length := by
  induction xs generalizing t with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · have := valid.1; simp; omega
    · have := ih valid.2.2 _ mem; simp; omega

/-- Compile every term of the actual post-cut suffix. The pre-cut optimum
for outsiders can afford a warm-up large enough for all replay blocks. -/
theorem oversized {q : Nat} (hq : 2≤q) {c : Fin q} {pre rest : List (Tree q)} {y S : Tree q}
    (valid : TreeLegal 2 (pre++y::rest)) (allowed : ∀T∈pre, ¬Pure c T)
    (cut : Pure c y) (earlier : ∀ k, k≠c → ∃T∈pre, Pure k T)
    (palette : q≤pre.length+1) (late : S∈rest) (out : ¬Pure c S) (big : 2+pre.length<S.n) :
    2+(pre++y::rest).length≤W c+peak (W c) (fun _ : Tree 1 => True) := by
  classical
  let j := 2+pre.length
  let J := max 64 j
  have large : 64≤J := Nat.le_max_left ..
  have upper : j≤J := Nat.le_max_right ..
  obtain ⟨prior,post,cross⟩ := splitLegal valid
  have dbl := FiniteFunding.doubled prior allowed
    (fun T ht => cross T ht S (List.mem_cons_of_mem _ late)) out (Nat.le_of_lt big)
  have fund := FiniteFunding.funded c hq
  have mag := DecimalReduction.magnitude
  have pay : 2*J≤W c := by dsimp [J,j]; omega
  have witnesses (k : Fin q) : ∃ P, (P∈pre ∨ P=y) ∧ Pure k P := by
    by_cases eq : k=c
    · subst k; exact ⟨y,Or.inr rfl,cut⟩
    · obtain ⟨P,hp,col⟩ := earlier k eq
      exact ⟨P,Or.inl hp,col⟩
  let p (k : Fin q) := (witnesses k).choose
  have cert (k : Fin q) := (witnesses k).choose_spec
  have pure : ∀ k v, (p k).colour v=k := fun k => (cert k).2
  have dims : ∀ k, (p k).n≤J := by
    intro k
    rcases (cert k).1 with hp|he
    · exact Nat.le_trans (memberSize prior _ hp) upper
    · change (p k).n≤J
      change p k=y at he
      rw [he]; exact Nat.le_trans post.1 upper
  have avoids : ∀ T∈rest, ∀ k, ¬Nonempty (Embedding (p k) T) := by
    intro T ht k
    rcases (cert k).1 with hp|he
    · exact cross (p k) hp T (List.mem_cons_of_mem _ ht)
    · change p k=y at he; rw [he]; exact post.2.1 T ht
  have colors : q≤J := Nat.le_trans (by dsimp [j]; omega : q≤j) upper
  obtain ⟨warm,warmLegal,clock,star⟩ := FiniteWarmup.warmup large upper pay
  obtain ⟨ys,legal,count,omits⟩ := FiniteWarmup.replay large colors p pure dims rest post.2.2 avoids
  have combined := DecimalExchange.join warmLegal (relax legal clock) (by
    intro a ha b hb cmp
    obtain ⟨f⟩ := star a ha
    obtain ⟨g⟩ := cmp
    exact omits b hb ⟨g.comp f⟩)
  have cap := (peakSpec (W c) (fun _ : Tree 1 => True)).2 _ combined (fun _ _ => trivial)
  have pos : 1≤FiniteWarmup.multiplier J := Nat.pow_pos (show 0<J+3 by omega)
  have hj := Nat.mul_le_mul_right (j+2) pos
  have hr := Nat.mul_le_mul_right rest.length pos
  simp only [Nat.one_mul] at hj hr
  simp only [List.length_append,List.length_cons] at cap ⊢
  dsimp [j] at hj; omega

/-- One protected colour is obtained from an attained unrestricted maximum.
Every such protected-colour endpoint is independently attainable as a lower bound. -/
theorem global (q : Nat) (hq : 2≤q) :
    ∃ c : Fin q, TREE (q+1)+1=W c+peak (W c) (fun _ : Tree 1 => True) := by
  classical
  obtain ⟨xs,valid,_,count⟩ := (peakSpec 2 (fun _ : Tree q => True)).1
  suffices bound : ∃ c : Fin q, 2+xs.length≤W c+peak (W c) (fun _ : Tree 1 => True) by
    obtain ⟨c,hi⟩ := bound
    refine ⟨c,?_⟩
    rw [OpeningEquivalence.exactOpening]
    have lo := FiniteFunding.protect c
    omega
  obtain ⟨c,pre,y,rest,rfl,cut,allowed,prior,width⟩ :=
    FiniteCut.maximumOrientation (by omega : 0<q) valid count
  refine ⟨c,?_⟩
  by_cases fits : ∀ T∈rest, ¬Pure c T → T.n≤2+pre.length
  · exact FiniteFunding.cheap valid allowed cut fits
  · obtain ⟨T,h⟩ := Classical.not_forall.mp fits
    obtain ⟨here,h⟩ := Classical.not_imp.mp h
    obtain ⟨outside,tooBig⟩ := Classical.not_imp.mp h
    exact oversized hq valid allowed cut prior width here outside (by omega)

#print axioms oversized
#print axioms global
end FiniteAbsorption
