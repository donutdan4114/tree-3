import TreeThree.TwoCoordCut

/-! Equality forces a newly opened finite line to be cleared in
descending order before the next drop in either coordinate. -/
namespace TreeThree.TwoCoord
open OrdinaryQuadrant

def line (f : Nat → Cell) : Nat → List Cell
  | 0 => []
  | m+1 => f m :: line f m

theorem lineLength (f : Nat → Cell) (m : Nat) : (line f m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [line,ih]

theorem lineMem {f : Nat → Cell} {m : Nat} {x : Cell} :
    x ∈ line f m ↔ ∃ j < m, x = f j := by
  induction m with
  | zero => simp [line]
  | succ m ih =>
    rw [line,List.mem_cons,ih]
    constructor
    · rintro (e|⟨j,h,e⟩)
      · exact ⟨m,by omega,e⟩
      exact ⟨j,by omega,e⟩
    rintro ⟨j,h,e⟩
    by_cases eq : j=m
    · exact Or.inl (by rw [e,eq])
    exact Or.inr ⟨j,by omega,e⟩

/-- Equality in the potential bound for a play confined to two strips
and a finite list. -/
structure Tight (p r w : Nat) (extra xs : List Cell) : Prop where
  play : Play w xs
  cover : Covered p r extra xs
  clock : p+r+2 ≤ w
  eq : w+xs.length+2 = 2^(p+r)*(w+extra.length-(p+r)+2)

theorem Tight.empty {p r w : Nat} {extra : List Cell} (st : Tight p r w extra []) :
    p+r=0 ∧ extra.length=0 := by
  have e := st.eq
  have c := st.clock
  let A := w+extra.length-(p+r)+2
  have big : 2 ≤ A := by dsimp [A]; omega
  have h := Nat.mul_le_mul_right A (linearPow (p+r))
  have h' := Nat.mul_le_mul_left (p+r) big
  rw [Nat.add_mul,Nat.one_mul] at h
  change w+0+2 = 2^(p+r)*A at e
  have av : w+extra.length+2 = A+(p+r) := by dsimp [A]; omega
  omega

theorem drain {p r w m : Nat} {f : Nat → Cell} {xs : List Cell}
    (mono : ∀ i j, i ≤ j → below (f i) (f j))
    (st : Tight p r w (line f m) xs) :
    ∃ ys, xs = line f m ++ ys ∧ Tight p r (w+m) [] ys := by
  induction m generalizing w xs with
  | zero => exact ⟨xs,rfl,st⟩
  | succ m ih =>
    cases xs with
    | nil => have h := st.empty.2; rw [lineLength] at h; omega
    | cons x xs =>
      have no : ¬(x.1 < p ∨ x.2 < r) := by
        intro hit
        have h := (cutEq st.play st.cover st.clock st.eq hit).1
        rw [lineLength] at h
        omega
      have h := st.cover x (.head _)
      obtain ⟨j,lt,rfl⟩ := lineMem.mp
        (h.elim (fun a => (no (.inl a)).elim) (fun a => a.resolve_left (fun b => no (.inr b))))
      have sub : Covered p r (line f j) xs := by
        intro z hz
        rcases st.cover z (.tail _ hz) with c|c|c
        · exact .inl c
        · exact .inr (.inl c)
        obtain ⟨i,_,rfl⟩ := lineMem.mp c
        exact .inr (.inr (lineMem.mpr ⟨i,Nat.lt_of_not_ge
          (fun le => st.play.2.1 _ hz (mono j i le)),rfl⟩))
      have clock := st.clock
      have top := coverUpper st.play.2.2 sub (by omega)
      have eq := st.eq
      rw [lineLength] at top
      rw [lineLength,List.length_cons] at eq
      have cmp : 2^(p+r)*(w+(m+1)-(p+r)+2) ≤ 2^(p+r)*(w+1+j-(p+r)+2) := by omega
      have := Nat.le_of_mul_le_mul_left cmp (Nat.two_pow_pos (p+r))
      have same : j=m := by omega
      subst j
      have rest : Tight p r (w+1) (line f m) xs := by
        refine ⟨st.play.2.2,sub,by omega,?_⟩
        rw [lineLength, show w+1+m=w+(m+1) by omega]
        omega
      obtain ⟨ys,rfl,next⟩ := ih rest
      exact ⟨ys,rfl,by rw [show w+(m+1)=w+1+m by omega]; exact next⟩

#print axioms drain
end TreeThree.TwoCoord
