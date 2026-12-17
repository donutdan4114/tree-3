import TreeThree.BinPattern

/-! A long exceptional path and a ternary star force one of three patterns.
Follow the path while the star remains on it. If the star branches off,
the rest of the path supplies a dense arm. -/

namespace TreeThree.BinHeight
open StandardTree NativeChildren BinarySpine NativeCharts ChartBranches
open NativeChartExtraction NativeChartBounds
open BinaryNative (top)
open NativeBranches (real)
open NativeComb (leaf)
open BinPattern (cap triple side)

private theorem largeMember {a d : Nat} (xs : List Nat) (init : a ≤ d)
    (large : d < xs.foldl max a) : ∃ y ∈ xs, d < y := by
  induction xs generalizing a with
  | nil => simp at large; omega
  | cons y ys ih =>
    by_cases h : y ≤ d
    · obtain ⟨z,hz,k⟩ := ih (Nat.max_le.mpr ⟨init,h⟩) large
      exact ⟨z,List.mem_cons_of_mem _ hz,k⟩
    · exact ⟨y,by simp,by omega⟩

private theorem twoMore {p : TreePoint}
    (align : Align (top (real BinPattern.star)) p) (i : Branch p) :
    ∃ j k : Branch p, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨_,g,inj,_⟩ := align
  let f (z : Fin 3) := g (NativeGraft.child 0 (fun _ : Fin 3 => leaf) z)
  have uniq {x y : Fin 3} (eq : f x = f y) : x = y :=
    NativeGraft.childInj _ _ (inj _ _ eq)
  have ab : f 0 ≠ f 1 := fun e => (by decide : (0 : Fin 3) ≠ 1) (uniq e)
  have ac : f 0 ≠ f 2 := fun e => (by decide : (0 : Fin 3) ≠ 2) (uniq e)
  have bc : f 1 ≠ f 2 := fun e => (by decide : (1 : Fin 3) ≠ 2) (uniq e)
  by_cases h : i = f 0
  · subst i; exact ⟨_,_,ab,ac,bc⟩
  by_cases k : i = f 1
  · subst i; exact ⟨_,_,Ne.symm ab,bc,ac⟩
  exact ⟨_,_,h,k,ab⟩

private theorem atRoot {p : TreePoint} {d : Nat} (i : Branch p)
    (tall : Below (top (real (dense d))) (pointAt p i))
    (align : Align (top (real BinPattern.star)) p) :
    Below (top (real (triple (dense d)))) p := by
  obtain ⟨j,k,ij,ik,jk⟩ := twoMore align i
  let f (x : Fin 3) := if x.val = 0 then i else if x.val = 1 then j else k
  apply NativeGraft.assign (ks:=BinPattern.arms3 (dense d)) (Subsingleton.elim _ _) f
  · intro x y eq
    apply Fin.ext
    have xx := x.isLt
    have yy := y.isLt
    unfold f at eq
    have ji := Ne.symm ij
    have ki := Ne.symm ik
    have kj := Ne.symm jk
    have l : x.val=0 ∨ x.val=1 ∨ x.val=2 := by omega
    have r : y.val=0 ∨ y.val=1 ∨ y.val=2 := by omega
    rcases l with l|l|l <;> rcases r with r|r|r <;> simp [l,r,ij,ik,jk,ji,ki,kj] at eq ⊢
  · intro x
    unfold BinPattern.arms3
    by_cases h : x.val = 0
    · simpa [f,h] using tall
    · rw [if_neg h]
      exact leafIn _

private theorem atSide {p : TreePoint} {d : Nat} (i j : Branch p) (ne : i ≠ j)
    (tall : Below (top (real (dense d))) (pointAt p i))
    (hit : Below (top (real BinPattern.star)) (pointAt p j)) :
    Below (top (real (side (dense d)))) p := by
  let f (x : Fin 2) := if x.val = 0 then j else i
  apply NativeGraft.assign (ks:=CompilerMarkers.pairKids BinPattern.star (dense d))
    (Subsingleton.elim _ _) f
  · intro x y eq
    apply Fin.ext
    have xx := x.isLt
    have yy := y.isLt
    unfold f at eq
    have l : x.val=0 ∨ x.val=1 := by omega
    have r : y.val=0 ∨ y.val=1 := by omega
    rcases l with l|l <;> rcases r with r|r <;> simp [l,r,ne,Ne.symm ne] at eq ⊢
  · intro x
    by_cases h : x.val = 0
    · simpa [CompilerMarkers.pairKids,f,h] using hit
    · simpa [CompilerMarkers.pairKids,f,h] using tall

private theorem descend (p : TreePoint) (d k : Nat)
    (many : d+k+1 < height (describe p)) (hit : Below (top (real BinPattern.star)) p) :
    Below (top (real (cap k))) p ∨ Below (top (real (triple (dense d)))) p ∨
      Below (top (real (side (dense d)))) p := by
  cases k with
  | zero => exact Or.inl hit
  | succ k =>
    rw [describe] at many
    split at many
    · rename_i i only
      rw [heightRaise] at many
      have down : Below (top (real BinPattern.star)) (pointAt p i) := by
        rcases (nativeMatchOrDive ..).mp hit with align|⟨j,hj⟩
        · obtain ⟨j,_,ne,_⟩ := twoMore align i
          have mem := inBranches p j
          rw [only,List.mem_singleton] at mem
          exact (ne mem.symm).elim
        · have mem := inBranches p j
          rw [only,List.mem_singleton] at mem
          subst j; exact hj
      have up := region p _ i.property.1
      rcases descend (pointAt p i) d (k+1) many down with a|b|c
      · exact Or.inl (NativeGraft.comp a up)
      · exact Or.inr (Or.inl (NativeGraft.comp b up))
      · exact Or.inr (Or.inr (NativeGraft.comp c up))
    · rename_i nonun
      rw [height] at many
      obtain ⟨n,hn,high⟩ := largeMember _ (Nat.zero_le (d+k+1)) (by omega :
        d+k+1 < (((exceptional p).map (fun j => describe (pointAt p j))).map height).foldl max 0)
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hn
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
      have tall := denseIn (pointAt p i) d (by omega)
      rcases (nativeMatchOrDive ..).mp hit with align|⟨j,down⟩
      · exact Or.inr (Or.inl (atRoot i tall align))
      by_cases eq : i = j
      · subst j
        have up := region p _ i.property.1
        rcases descend (pointAt p i) d k high down with a|b|c
        · have manyBranches : 2 ≤ (branches p).length := by
            have pos := List.length_pos_of_mem (inBranches p i)
            apply Nat.le_of_not_gt; intro h
            obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp (show (branches p).length=1 by omega)
            exact nonun b hb
          obtain ⟨j,ne⟩ := another p i manyBranches
          exact Or.inl (forkAt p i j ne a)
        · exact Or.inr (Or.inl (NativeGraft.comp b up))
        · exact Or.inr (Or.inr (NativeGraft.comp c up))
      · exact Or.inr (Or.inr (atSide i j eq tall down))
termination_by mass p
decreasing_by all_goals apply smaller

theorem denseStar (p : TreePoint) (d : Nat)
    (many : 2*d+1 < height (describe p))
    (hit : Below (top (real BinPattern.star)) p) :
    Below (top (real (cap d))) p ∨ Below (top (real (triple (dense d)))) p ∨
      Below (top (real (side (dense d)))) p :=
  descend p d d (by omega) hit

#print axioms denseStar
end TreeThree.BinHeight
