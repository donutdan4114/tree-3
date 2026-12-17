import TreeThree.Recode
import TreeThree.Clocks
import NativeSheets

/-! An upper bound on interleavings of tagged bad sequences.
The number of full-dimensional tags is charged in the iteration count.
Short tags are charged only in the starting argument. -/
namespace TreeThree.Interleave
open TreeResearch Classes Clocks

def Coarse (m : Nat) := ∀ {D t : Nat} {xs : List Cell}, 1 ≤ D → 1 ≤ t →
    play t xs → fitsRoom m D 0 xs →
    t+xs.length+1 ≤ iter m (D+1) (16*m*D*(t+1))

theorem scalar : Coarse 1 := by
  intro D t xs hD ht ok range
  let f (x : Cell) := NativeSheets.Tag.line x.id (cost x)
  have dim (x) (h : x ∈ xs) : x.vec.length = 1 ∧ x.id < D := by
    rcases range x h with a|a <;> omega
  have valid : NativeSheets.Play t (xs.map f) := by
    apply transfer f ok _ (fun _ _ => Nat.le_refl _)
    intro x hx y hy cmp
    obtain ⟨a,ea⟩ := List.length_eq_one_iff.mp (dim x hx).1
    obtain ⟨b,eb⟩ := List.length_eq_one_iff.mp (dim y hy).1
    simpa [NativeSheets.below,f,cost,ea,eb,below,CombReplay.fits] using cmp
  have cover : ∀ y ∈ xs.map f, NativeSheets.Within 0 D y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (dim x hx).2
  have cap := NativeSheets.lineBound D t _ valid cover
  rw [List.length_map,Nat.mul_comm] at cap
  refine cap.trans ?_
  have grow := Nat.le_mul_of_pos_right (16*1*D) (by omega : 0 < t+1)
  rw [iter_one _ _ (by omega)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.le_mul_of_pos_left _ (by omega))

private theorem stage {m D : Nat} (hm : 2 ≤ m) (hD : 1 ≤ D)
    (lower : Coarse (m-1)) {k l t : Nat} {xs : List Cell} (ht : 1 ≤ t)
    (hk : k ≤ D) (hl : l ≤ D+(D-k)*t) (ok : play t xs) (range : fitsRoom m k l xs) :
    16*m*D*(t+xs.length+1) ≤ iter m (k+1) (16*m*D*(t+1)) := by
  induction k using Nat.strongRecOn generalizing t l xs with
  | ind k ih =>
    obtain ⟨pre,tail,rfl,small,kind⟩ := GlobalExchange.splitAt (fun x => x.vec.length=m) xs
    obtain ⟨first,rest,_⟩ := GlobalExchange.splitLegal ok
    have width : l ≤ m*D*t+D := by
      have h : D-k ≤ m*D := (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
      have := Nat.mul_le_mul_right t h
      omega
    have use : fitsRoom (m-1) (m*D*t+D) 0 pre := by
      intro x hx
      have ne := small x hx
      rcases range x (List.mem_append_left _ hx) with a|a
      · exact (ne a.1).elim
      · exact Or.inl ⟨by omega, a.2.trans_le width⟩
    have cap := lower (by omega) ht first use
    have grow := charge hm hD ht cap
    rcases kind with rfl|⟨x,ys,rfl,dim⟩
    · rw [List.append_nil,iter_succ]
      exact (Nat.mul_le_mul_left _ (by omega : t+pre.length+1 ≤ t+pre.length+2)).trans
        (grow.trans (iter_grow _ _ _))
    · have allowed : fitsRoom m k l (x::ys) :=
        fun y hy => range y (List.mem_append_right _ hy)
      cases k with
      | zero =>
        have impossible := allowed x (.head _)
        unfold room at impossible
        omega
      | succ k =>
        obtain ⟨zs,valid,space,len⟩ := release dim rest allowed
        have new : l+(t+pre.length) ≤ D+(D-k)*(t+pre.length+1) := by
          have up := Nat.mul_le_mul_left (D-(k+1)) (by omega : t ≤ t+pre.length+1)
          have eq : D-k = D-(k+1)+1 := by omega
          rw [eq,Nat.add_mul,Nat.one_mul]
          omega
        have next := ih k (by omega) (by omega) (by omega) new valid space
        rw [List.length_append,List.length_cons,
          show t+(pre.length+(ys.length+1))+1 = t+pre.length+1+zs.length+1 by omega]
        exact next.trans (iter_mono m (k+1) grow)

private theorem unscale {m D t n z : Nat} (hm : 2 ≤ m) (hD : 1 ≤ D)
    (h : 16*m*D*(t+n+1) ≤ z) : t+n+1 ≤ z :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hD)).trans h

theorem coarse {m : Nat} (hm : 1 ≤ m) : Coarse m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 1 ≤ m
    · rename_i D t xs
      intro hD ht ok range
      have dim : 2 ≤ m+1 := by omega
      exact unscale dim hD (stage dim hD (ih h) ht (Nat.le_refl _) (Nat.zero_le _) ok range)
    · rw [show m=0 by omega]
      exact scalar

theorem bound {m D k l t : Nat} {xs : List Cell} (hm : 2 ≤ m) (hD : 1 ≤ D)
    (ht : 1 ≤ t) (hk : k ≤ D) (hl : l ≤ D) (ok : play t xs) (range : fitsRoom m k l xs) :
    t+xs.length+1 ≤ iter m (k+1) (16*m*D*(t+1)) :=
  unscale hm hD (stage hm hD (coarse (by omega)) ht hk (hl.trans (Nat.le_add_right _ _)) ok range)

#print axioms bound
end TreeThree.Interleave
