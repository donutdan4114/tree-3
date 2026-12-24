import TreeThree.FanFrame

/-! A frame stays below the degree cut. Its first r children account
for their own sizes, followed by at most one header and the tips. -/
namespace TreeThree.FanCut
open NativeComb (Mono leaf compose leafAt)
open NativeBranches (Enters constructorLaw)
open CompilerMarkers (enterChild embSize)
variable {n a d j k r : Nat} {G : Fin r → Mono} {H B : Mono}

theorem frameLow (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d) (an : a ≤ n)
    (nd : n ≤ d) (ad : n=d → a ≤ j-1) (mode : Mode n a k r)
    (lo : Low d (j-1) H) (good : ∀ i, Low d (j-1) (G i)) :
    Low d (j-1) (frame k G H) := by
  have each (i : Fin k) : Low d (j-1) (row k G H i) := by
    unfold row
    split
    · exact good _
    split
    · exact lo
    exact lowLeaf hd
  rcases mode with ⟨rfl,eq⟩|⟨eq,_,_⟩
  · have bound : k=d → r+1 ≤ j-1 := by
      intro h
      have := ad h
      omega
    exact lowGraft hd hj le nd bound each (fun i hi => rowOut hi)
  exact Low.join (by omega : k < d) each

theorem frameSize (rk : r ≤ k) (G : Fin r → Mono) (H : Mono) :
    (frame k G H).nodes.length ≤ 1+(∑ i,(G i).nodes.length)+H.nodes.length+k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le rk
  let F (i : Fin (r+l)) := (row (r+l) G H i).nodes.length
  have head : ∑ i : Fin r, F (Fin.castAdd l i) = ∑ i, (G i).nodes.length := by
    apply Finset.sum_congr rfl
    intro i _
    unfold F
    rw [rowIn (show (Fin.castAdd l i).val < r from i.isLt)]
    rfl

  have tail : ∑ i : Fin l, F (Fin.natAdd r i) ≤ H.nodes.length+l := by
    cases l with
    | zero => simp
    | succ l =>
      have e : F (Fin.natAdd r (0 : Fin (l+1))) = H.nodes.length := by
        unfold F
        rw [rowEnd (show (Fin.natAdd r (0 : Fin (l+1))).val = r from rfl)]
      have rest : ∑ i : Fin l, F (Fin.natAdd r i.succ) = ∑ _i : Fin l, 1 := by
        apply Finset.sum_congr rfl
        intro i _
        unfold F
        rw [rowOut (show r < (Fin.natAdd r i.succ).val from Nat.lt_add_of_pos_right (Nat.succ_pos i.val))]
        rfl
      rw [Fin.sum_univ_succ,e,rest]
      simp
  rw [frame,price,Fin.sum_univ_add F,head]
  omega

theorem frameContains (hn : 4 ≤ n) (ha : 1 ≤ a) (an : a ≤ n) (mode : Mode n a k r)
    (hit : Enters B H) (lt : B.nodes.length < H.nodes.length)
    (good : ∀ i, Enters (bump n a B) (G i)) :
    Enters (bump n a B) (frame k G H) ∧
      (bump n a B).nodes.length < (frame k G H).nodes.length := by
  rcases mode with ⟨e,eq⟩|⟨e,eq,_⟩
  · subst k
    have each (i : Fin n) : Enters (slots n a B i) (row n G H i) := by
      unfold slots
      split
      · by_cases hl : i.val < r
        · rw [rowIn hl]
          exact compose (bumpIn ha an) (good _)
        rw [rowEnd (by omega)]
        exact hit
      exact leafAt _
    refine ⟨(constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ h => h,each⟩),?_⟩
    rw [bump,frame,price,price]
    apply Nat.add_lt_add_left
    apply Finset.sum_lt_sum (fun i _ => embSize (each i))
    let i : Fin n := ⟨r,by omega⟩
    refine ⟨i,Finset.mem_univ _,?_⟩
    rw [rowEnd (show i.val = r from rfl),slots,if_pos (show i.val < a by change r < a; omega)]
    exact lt
  let i : Fin k := ⟨0,by omega⟩
  have sub : Enters (bump n a B) (row k G H i) := by
    rw [rowIn (by omega)]
    exact good _
  exact ⟨enterChild _ _ i sub,(embSize sub).trans_lt (shrink _ i)⟩

#print axioms frameLow
#print axioms frameSize
#print axioms frameContains
end TreeThree.FanCut
