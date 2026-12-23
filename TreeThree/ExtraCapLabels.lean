import TreeThree.ExtraCapSyntax
import TreeThree.ExtraCapSum
import TreeThree.FourInterval

/-! At the sixth turn all four estimates dominate a terminal-labelled
tree grammar with a common interface.  We can choose artificial cuts. -/
namespace TreeThree.ExtraCap
open Upper Trim

structure Pool (b : Code) (n : Nat) where
  tag : Nat → Raw
  valid : ∀ k, k < n → Valid b (tag k)
  fee : ∀ k, k < n → cost (tag k) ≤ k
  reflect : ∀ k, k < n → ∀ l, l < n → Emb (tag k) (tag l) → k ≤ l

def Ready (h : Nat) :=
  ∃ b, Nonempty (Pool b 4) ∧ Trim.bound (.tree .unit [b]) 6 ≤ h

theorem Pool.cut {b n} (p : Pool b n) {x i} (v : Valid b x) (fee : cost x ≤ i)
    (no : ∀ k, k < n → ¬ Emb x (p.tag k)) :
    ∃ c, Nonempty (Pool c n) ∧
      Trim.bound (.tree .unit [c]) (i+1+1) ≤ Trim.bound (.tree .unit [b]) (i+1) := by
  obtain ⟨s,m,r,_⟩ := Trim.descent v fee
  obtain ⟨f,h⟩ := code r
  have ok (k) (l : k < n) := h _ (p.valid k l) (no k l)
  exact ⟨s.1,⟨⟨f ∘ p.tag,fun k l => (ok k l).valid,
    fun k l => (ok k l).fee.trans (p.fee k l),fun k l j d e =>
      p.reflect k l j d ((ok k l).reflect _ (p.valid j d) (no j d) e)⟩⟩,terminal m⟩

theorem Pool.last {b} (p : Pool b 5) : Ready (Trim.bound (.tree .unit [b]) 5) := by
  let q : Pool b 4 := ⟨p.tag,fun k l => p.valid k (by omega),fun k l => p.fee k (by omega),
    fun k l j d => p.reflect k (by omega) j (by omega)⟩
  exact q.cut (p.valid 4 (by decide)) (p.fee 4 (by decide))
    (fun k l e => (Nat.not_le_of_gt l) (p.reflect 4 (by decide) k (by omega) e))

theorem four : Ready (Trim.bound FourLabels.language 6) := by
  have narrow {k l} (cmp : Emb (FourLabels.letter k) (FourLabels.letter l)) : k ≤ l := by
    induction k generalizing l with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      cases l with
      | zero => exact (Emb.no_rl cmp).elim
      | succ l => exact Nat.succ_le_succ (ih (Emb.right_iff.mp cmp))
  exact ⟨FourLabels.palette 4,⟨⟨FourLabels.letter,fun _ h => FourLabels.letterValid h,
    fun k _ => (FourLabels.letterCost k).le.trans (Nat.zero_le _),fun _ _ _ _ => narrow⟩⟩,
    Nat.le_refl _⟩

theorem payload : Ready (Trim.bound PayloadCode.language 5) := by
  apply Pool.last
  refine ⟨PayloadCode.units,?_,?_,?_⟩
  · intro k _
    apply Valid.bag
    intro y m
    have e := (List.mem_replicate.mp m).2
    subst y
    exact .unit
  · intro k _; simp [PayloadCode.units,cost,List.sum_replicate_nat]
  intro k _ l _ e
  obtain ⟨f,h,_⟩ := Emb.bag_iff.mp e
  simpa using NativeChildren.finiteInjection f h

private def line : Nat → Raw
  | 0 => green []
  | n+1 => green [line n]

private theorem lineGood (k) : Valid U (line k) ∧ cost (line k) = k+1 := by
  induction k with
  | zero => exact ⟨.node (.inl rfl) Valid.unit (by simp),by simp [line,green,cost]⟩
  | succ k ih =>
    exact ⟨.node (.inl rfl) Valid.unit (List.forall_mem_cons.mpr ⟨ih.1,by simp⟩),
      by simp [line,green,cost,ih.2]; omega⟩

private theorem lineOrder {k j} (e : Emb (line k) (line j)) : k ≤ j := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => exact Nat.le_refl _
    | succ k =>
      rcases Emb.node_iff.mp e with ⟨_,_,f,_,_⟩|⟨_,m,_⟩
      · exact (f ⟨0,by simp⟩).elim0
      contradiction
  | succ j ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rcases Emb.node_iff.mp e with ⟨_,_,f,_,sub⟩|⟨u,m,h⟩
      · have eq : f ⟨0,by simp⟩ = ⟨0,by simp⟩ :=
          Fin.ext (by have g : (f ⟨0,by simp⟩).val < 1 := (f _).isLt; simp)
        have small := sub ⟨0,by simp⟩
        rw [eq] at small
        exact Nat.succ_le_succ (ih small)
      obtain rfl := List.mem_singleton.mp m
      exact Nat.le.step (ih h)

private def cherry := green [green [],green []]

private theorem notLine (k) : ¬ Emb cherry (line k) := by
  have fail (xs : List Raw) (len : xs.length ≤ 1)
      (no : ∀ y∈xs, ¬ Emb cherry y) : ¬ Emb cherry (green xs) := by
    intro e
    rcases Emb.node_iff.mp e with ⟨_,_,f,inj,_⟩|⟨y,m,k⟩
    · have := NativeChildren.finiteInjection f inj
      simp at this
      omega
    exact no y m k
  induction k with
  | zero => exact fail [] (by simp) (by simp)
  | succ k ih => exact fail _ (by simp) (List.forall_mem_cons.mpr ⟨ih,by simp⟩)

private def mark (x : Raw) := Raw.right (.pair x (.left (.bag [])))
private def label : Nat → Raw
  | 0 => .left (.bag [])
  | k+1 => mark (line k)

private def labels := bagCover U [OpeningCeiling.void,OpeningCeiling.void]

private theorem markGood {x} (h : Valid U x) : Valid labels (mark x) :=
  .right (.pair h (.left (.bag (by simp))))

private def supply : Pool labels 5 where
  tag := label
  valid k _ := by
    cases k with
    | zero => exact .left (.bag (by simp))
    | succ l => exact markGood (lineGood l).1
  fee k _ := by
    cases k with
    | zero => simp [label,cost]
    | succ l => simp [label,mark,cost,(lineGood l).2]
  reflect k _ l _ e := by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      cases l with
      | zero => exact (Emb.no_rl e).elim
      | succ l => exact Nat.succ_le_succ (lineOrder (Emb.pair_iff.mp (Emb.right_iff.mp e)).1)

theorem fork : Ready (Trim.bound OpeningCeiling.fork 4) := by
  have v : Valid U cherry := .node (.inl rfl) Valid.unit
    (by simp; exact (lineGood 0).1)
  have no (k) (_ : k < 5) : ¬ Emb (mark cherry) (supply.tag k) := by
    intro e
    cases k with
    | zero => exact Emb.no_rl e
    | succ k => exact notLine k (Emb.pair_iff.mp (Emb.right_iff.mp e)).1
  obtain ⟨c,⟨q⟩,bound⟩ := supply.cut (i:=3) (markGood v) (by simp [mark,cherry,green,cost]) no
  obtain ⟨d,p,h⟩ := q.last
  exact ⟨d,p,h.trans bound⟩

theorem three : Ready (Trim.bound Upper.three 1) := by
  obtain ⟨b,u,h⟩ := fork
  exact ⟨b,u,h.trans (Syntax.fork.trans Syntax.two)⟩

#print axioms four
#print axioms payload
#print axioms fork
#print axioms three
end TreeThree.ExtraCap
