import TreeThree.FanPay

/-! Split the middle single-tree maximum into successive exact levels.
Each new level receives the allowance earned by all preceding levels. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open NativeComb (Mono compose leafAt)
open NativeBranches (real Enters constructorLaw)
open NativeAddresses (present)
open CompilerMarkers (marker)
open StarWarm (J B leaves)
open RayShape (tip chain)
variable {d j s k r n : Nat}

private theorem useShape {X : Mono} {A T : Tree 1} (into : E (real X) A)
    (out : E A (real X)) : Enters X (present T) ↔ E A T :=
  ⟨fun e => ProfileTrees.law.trans out
    (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) (RayShape.back T)),
   fun e => (NativeBranches.exact ..).mpr (ProfileTrees.law.trans into
      (ProfileTrees.law.trans e (RayShape.forth T)))⟩

private theorem tipToLeaf : Enters (present tip) NativeComb.leaf :=
  (NativeBranches.exact ..).mpr (ProfileTrees.law.trans (RayShape.back tip) (RayShape.tipIn _))

private theorem chainToEdge : Enters (present (chain 1)) edge :=
  (NativeBranches.exact ..).mpr (ProfileTrees.law.trans (RayShape.back _) (RayShape.edge le_rfl))

private theorem edgeToChain : Enters edge (present (chain 1)) :=
  (NativeBranches.exact ..).mpr (ProfileTrees.law.trans
    (TrioNext.reverse (RayShape.edge (T:=real edge) le_rfl) (RayShape.chainSize 1))
    (RayShape.forth _))

theorem biggerStar (k : Nat) (T : Tree 1) :
    Enters (marker (k+2) 1) (present T) ↔ E (B k) T := by
  apply useShape
  · exact (NativeBranches.exact ..).mp ((constructorLaw ..).mpr
      (.inl ⟨rfl,id,fun _ _ h => h,fun _ => leafAt _⟩))
  exact (NativeBranches.exact ..).mp ((constructorLaw ..).mpr
    (.inl ⟨rfl,id,fun _ _ h => h,fun _ => tipToLeaf⟩))

theorem elongated (k : Nat) (T : Tree 1) :
    Enters (D (k+1) 1) (present T) ↔ E (J k) T := by
  apply useShape
  · apply (NativeBranches.exact ..).mp
    refine (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ h => h,?_⟩)
    intro i
    cases i using Fin.cases with
    | zero => exact edgeToChain
    | succ i =>
      simp only [arms,Fin.val_succ,Nat.succ_ne_zero,Nat.succ_lt_succ_iff,
        Nat.not_lt_zero,↓reduceIte]
      exact leafAt _
  apply (NativeBranches.exact ..).mp
  refine (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ h => h,?_⟩)
  intro i
  cases i using Fin.cases with
  | zero => exact chainToEdge
  | succ i =>
    simp only [id,arms,Fin.val_succ,Nat.succ_ne_zero,Nat.succ_lt_succ_iff,
      Nat.not_lt_zero,↓reduceIte]
    exact tipToLeaf

theorem middleClass (pos : 1 ≤ d) : classAt d d = MarkedCut.mid (d-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  funext T
  apply propext
  simp only [classAt,Low,MarkedCut.mid,Nat.add_sub_cancel,lt_self_iff_false,
    false_implies,and_true,true_and,biggerStar,elongated,and_comm,Nat.succ_sub_one]

/-- Trees of exact level j. -/
def H (d j : Nat) (T : Tree 1) := Level d j (present T)

theorem firstClass (d : Nat) : classAt d 1 = H d 1 := rfl

theorem lowerClass (hj : 2 ≤ j) (le : j ≤ d) :
    Inside (classAt d j) (below d j) = classAt d (j-1) := by
  funext T
  apply propext
  constructor
  · rintro ⟨a,b⟩
    exact ⟨lower hj a b,a.2⟩
  intro a
  have no := a.1.2 (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at no
  exact ⟨⟨⟨a.1.1,fun _ e => no (compose (dMono (Nat.le_succ j)) e)⟩,a.2⟩,no⟩

theorem upperClass (hj : 1 ≤ j) :
    Outside (classAt d j) (below d j) = H d j := by
  funext T
  apply propext
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a.1,not_not.mp b⟩
  rintro ⟨a,b⟩
  exact ⟨⟨a,compose (dMono hj) b⟩,fun miss => miss b⟩

theorem belowClosed (d j : Nat) (S T : Tree 1) (e : E S T) (miss : below d j T) :
    below d j S :=
  fun hit => miss (compose hit (RayShape.convertE.mpr e))

theorem recurrence (hj : 2 ≤ j) (le : j ≤ d)
    (pay : Affordable s (classAt d j) (below d j)) :
    peak s (classAt d j) =
      peak s (H d j) + peak (s+peak s (H d j)) (classAt d (j-1)) := by
  rw [GlobalExchange.factor _ _ (belowClosed d j) pay,lowerClass hj le,
    upperClass (by omega : 1 ≤ j)]

/-- Run the level maxima in order j, j-1, ..., 1 with their earned allowances. -/
def blocks (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j+1, s =>
    let len := peak s (H d (j+1))
    len + blocks d j (s+len)

theorem levels (pos : 1 ≤ j) (le : j ≤ d) (large : 1000*d ≤ s)
    (pay : ∀ i t, 2 ≤ i → i ≤ d → 1000*d ≤ t → Affordable t (classAt d i) (below d i)) :
    peak s (classAt d j) = blocks d j s := by
  induction j,pos using Nat.le_induction generalizing s with
  | base => rw [blocks,blocks,Nat.add_zero,firstClass]
  | succ i hi ih =>
    have hj : 2 ≤ i+1 := by omega
    rw [recurrence hj le (pay _ _ hj le large),Nat.add_sub_cancel,blocks,
      ih (by omega) (by omega)]

theorem single (hd : 7 ≤ d) (large : 1000*d ≤ s)
    (pay : ∀ j t, 2 ≤ j → j ≤ d → 1000*d ≤ t → Affordable t (classAt d j) (below d j)) :
    peak s (MarkedCut.mid (d-1)) = blocks d d s := by
  rw [← middleClass (by omega : 1 ≤ d)]
  exact levels (by omega) le_rfl large pay

/-- The marked single term in every actual pair factorization with excess ≥ 2. -/
theorem pairLevels (eq : n+1 = leaves-1) (lo : 2 ≤ r)
    (pay : ∀ j t, 2 ≤ j → j ≤ n+2 → 1000*(n+2) ≤ t →
      Affordable t (classAt (n+2) j) (below (n+2) j)) :
    ∃ p, Trio.Maximum (MiddleSingle.Large (n+1)) (3*(n+4)+r) p ∧
      1000*(n+2) ≤ n+4+r+p ∧
      FivePair.pairs r = p + blocks (n+2) (n+2) (n+4+r+p) := by
  have hd : 7 ≤ n+2 := by unfold leaves at eq; omega
  obtain ⟨p,m,z⟩ := FivePair.factor eq lo
  obtain ⟨ws,play,long,legal⟩ := InsideWarm.supply eq
  have bound := m.2 ws (TreeResearch.relax play (by omega)) (fun x h => (legal x h).1)
  have large : 1000*(n+2) ≤ n+4+r+p := by omega
  refine ⟨p,m,large,?_⟩
  rw [← single hd large pay]
  exact z

/-- At the first pair price, retain the compulsory opening and the strict residual. -/
theorem restLevels (eq : n+1 = leaves-1)
    (pay : ∀ j t, 2 ≤ j → j ≤ n+2 → 1000*(n+2) ≤ t →
      Affordable t (classAt (n+2) j) (below (n+2) j)) :
    ∃ g, Trio.Maximum (Inside.Rest n) (3*(n+4)+3) g ∧
      1000*(n+2) ≤ n+4+3+g ∧
      FivePair.pairs 2 = 1+g + blocks (n+2) (n+2) (n+4+3+g) := by
  have hd : 7 ≤ n+2 := by unfold leaves at eq; omega
  obtain ⟨g,m,z⟩ := Inside.length eq
  have bound := InsideDepth.continuation eq m
  have h : 1000*(n+2) ≤ 1000*Trio.initial := by
    unfold leaves at eq
    unfold Trio.initial
    omega
  have large : 1000*(n+2) ≤ n+4+3+g := by
    have := h.trans Nat.lt_two_pow_self.le
    omega
  refine ⟨g,m,large,?_⟩
  rw [← single hd large pay]
  exact z

#print axioms biggerStar
#print axioms elongated
#print axioms middleClass
#print axioms firstClass
#print axioms lowerClass
#print axioms upperClass
#print axioms belowClosed
#print axioms recurrence
#print axioms levels
#print axioms single
#print axioms pairLevels
#print axioms restLevels
end TreeThree.FanCut
end
