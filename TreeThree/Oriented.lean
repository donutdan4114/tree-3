import MultiGlobal

/-! Track the actual permutation in MultiOrder.orientation. Sharpen
MultiGlobal.oversized by using only the clock inequality and keeping
the strict slack in its replay. Both proofs adapt those local sources. -/
namespace TreeThree.Oriented
open TreeResearch GlobalExchange StandardTree MultiOrder

theorem orient {t q} (C : Fin q) (xs : List (Tree q)) (good : TreeLegal t xs) :
    ∃ a ys, xs.map (paint a C) = ys ∧ TreeLegal t ys ∧ ys.length=xs.length ∧
      (Permit (fun T => ¬Only C T) ys ∨ ∃ pre y rest, ys=pre++y::rest ∧
        Permit (fun T => ¬Only C T) pre ∧ (∀ k, k≠C → ∃ p∈pre, Only k p) ∧ Only C y) := by
  classical
  by_cases hc : Complete xs
  · have empty : ¬Complete ([] : List (Tree q)) := fun h => by obtain ⟨p,hp,_⟩ := h C; simp at hp
    obtain ⟨pre,y,rest,rfl,np,cp⟩ := firstHit Complete [] xs empty (by simpa using hc)
    simp only [List.nil_append] at np cp
    obtain ⟨k,hk⟩ := Classical.not_forall.mp np
    have pureIn (k' : Fin q) : ∃ p, (p∈pre ∨ p=y) ∧ Only k' p := by
      obtain ⟨p,hp,h⟩ := cp k'
      exact ⟨p,by simpa using hp,h⟩
    have yk : Only k y := by
      obtain ⟨p,hp|rfl,h⟩ := pureIn k
      · exact (hk ⟨p,hp,h⟩).elim
      · exact h
    have others (k' : Fin q) (ne : k'≠k) : ∃ p∈pre, Only k' p := by
      obtain ⟨p,hp|rfl,h⟩ := pureIn k'
      · exact ⟨p,hp,h⟩
      · exact (ne (onlyUnique h yk)).elim
    let f := paint k C
    refine ⟨k,(pre++y::rest).map f,rfl,paintLegal k C good,by simp,Or.inr ⟨pre.map f,f y,rest.map f,by simp,?_,?_,?_⟩⟩
    · intro T hT
      obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hT
      intro h
      rw [←swapFirst k C] at h
      exact hk ⟨S,hS,(paintOnly k C k S).mp h⟩
    · intro k' ne
      have cne : swap k C k'≠k := by
        intro e
        have : swap k C k'=swap k C C := e.trans (by
          unfold swap; by_cases h : C=k
          · subst h; simp
          · simp [h])
        exact ne (swapInj this)
      obtain ⟨p,hp,h⟩ := others _ cne
      refine ⟨f p,List.mem_map_of_mem hp,?_⟩
      have := (paintOnly k C (swap k C k') p).mpr h
      rwa [swapSwap] at this
    · rw [←swapFirst k C]; exact (paintOnly k C k y).mpr yk
  · obtain ⟨k,hk⟩ := Classical.not_forall.mp hc
    let f := paint k C
    refine ⟨k,xs.map f,rfl,paintLegal k C good,by simp,Or.inl ?_⟩
    intro T hT
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hT
    intro h
    rw [←swapFirst k C] at h
    exact hk ⟨S,hS,(paintOnly k C k S).mp h⟩

private theorem memberSize {t q} {xs : List (Tree q)} (valid : TreeLegal t xs) :
    ∀ x∈xs, x.n≤t+xs.length := by
  induction xs generalizing t with
  | nil => simp
  | cons T ts ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · have := valid.1; simp; omega
    · have := ih valid.2.2 _ mem; simp; omega

theorem early {r : Nat} {pre : List (Tree (r+2))} {y : Tree (r+2)} {rest : List (Tree (r+2))}
    (valid : TreeLegal 2 (pre++y::rest))
    (pures : ∀ k, k≠designated r → ∃ p∈pre, Only k p) (pureY : Only (designated r) y)
    (doubled : 2*(2+pre.length) ≤ W r) :
    2+(pre++y::rest).length<W r+peak (W r) (fun _ : Tree 1 => True) := by
  classical
  let C := designated r
  let j := 2+pre.length
  let J := max 64 j
  have large : 64≤J := Nat.le_max_left ..
  have upper : j≤J := Nat.le_max_right ..
  obtain ⟨prior,post,cross⟩ := splitLegal valid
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

#print axioms orient
#print axioms early
end TreeThree.Oriented
