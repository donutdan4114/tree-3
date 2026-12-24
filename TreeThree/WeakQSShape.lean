import TreeThree.WeakQSBase

/-! For either obstruction, each immediate child belongs to the paths
or a single increasing family of one-fork trees of size 3+j. -/
namespace TreeThree.WeakQS
open TreeResearch
open NativeBranches (Enters)
open NativeComb (Mono leaf compose ident leafAt)
open CompilerMarkers (pair sizePair)
open MarkerRank (stem unary)
open BinaryBudget (BinaryCode)
open GreenStem (Run path branch pathSize)
open WeakTree


variable {D : Nat → Mono} {X Y : Mono}

def Child (D : Nat → Mono) (X : Mono) :=
  (∃ i, X = path i) ∨ ∃ j, Same (D j) X

theorem protect (c : Classified D X) (e : Same X Y) : Classified D Y := by
  obtain ⟨x,v,u⟩ := c
  exact ⟨x,v,u.trans e⟩

theorem asPath (D : Nat → Mono) (i : Nat) : Classified D (path i) := by
  refine ⟨⟨.root,0,i⟩,fun _ => Nat.zero_le i,?_⟩
  cases i <;> exact Same.refl _

theorem asPair (x : Child D X) (y : Child D Y) : Classified D (pair X Y) := by
  rcases x with ⟨i,rfl⟩|⟨i,e⟩ <;> rcases y with ⟨j,rfl⟩|⟨j,f⟩
  · rcases Nat.le_total i j with h|h
    · exact ⟨⟨.root,i+1,j+1⟩,fun _ => Nat.succ_le_succ h,Same.refl _⟩
    exact ⟨⟨.root,j+1,i+1⟩,fun _ => Nat.succ_le_succ h,swapped _ _⟩
  · exact ⟨⟨.q,i+1,j⟩,fun h => (h rfl).elim,(Same.refl _).paired f⟩
  · exact ⟨⟨.q,j+1,i⟩,fun h => (h rfl).elim,
      ((Same.refl _).paired e).trans (swapped _ _)⟩
  rcases Nat.le_total i j with h|h
  · exact ⟨⟨.s,i,j⟩,fun _ => h,e.paired f⟩
  exact ⟨⟨.s,j,i⟩,fun _ => h,(f.paired e).trans (swapped _ _)⟩

theorem classify (D : Nat → Mono) (b : BinaryCode X)
    (child : ∀ Y, Normal Y → Enters (unary Y) X → Child D Y) : Classified D X := by
  obtain ⟨A,n,e⟩ := normalize X b
  apply protect _ e
  cases n with
  | tip => exact asPath D 0
  | one n =>
    rcases child _ n (compose (ident _) e.1) with ⟨i,rfl⟩|⟨j,u⟩
    · exact asPath D (i+1)
    exact ⟨⟨.q,0,j⟩,fun h => (h rfl).elim,u.up⟩
  | two x y =>
    exact asPair (child _ x (compose (riseL (ident _) _) e.1))
      (child _ y (compose (riseR _ (ident _)) e.1))

def J (j : Nat) := branch j 0 0
def K (j : Nat) := branch 0 0 j

theorem stemFamily : Family J where
  size j := by simp [J,branchSize]
  mono e := branchMono e le_rfl le_rfl
  height j := by
    induction j with
    | zero => exact riseL (ident _) _
    | succ j ih => exact monoU ih

theorem forkFamily : Family K where
  size j := by simp [K,branchSize]
  mono e := branchMono le_rfl le_rfl e
  height j := riseR _ (ident _)

theorem leafOnly (x : Normal X) (no : ¬ Enters (path 1) X) : X = leaf := by
  cases x with
  | tip => rfl
  | one n => exact (no (monoU (leafAt _))).elim
  | two a b => exact (no (riseL (leafAt _) _)).elim

theorem stemChild (x : Normal X) (no : ¬ Enters (branch 0 0 1) X) : Child J X := by
  induction x with
  | tip => exact .inl ⟨0,rfl⟩
  | one _ ih =>
    rcases ih (fun h => no (up h)) with ⟨i,rfl⟩|⟨j,s⟩
    · exact .inl ⟨i+1,rfl⟩
    exact .inr ⟨j+1,s.up⟩
  | two a b _ _ =>
    have e := leafOnly a (fun h => no (compose (swap _ _) (monoPair h (leafAt _))))
    have f := leafOnly b (fun h => no (monoPair (leafAt _) h))
    rw [e,f]
    exact .inr ⟨0,Same.refl _⟩

theorem smallShape (b : BinaryCode X) (no : ¬ Enters (branch 1 0 1) X) :
    Classified J X :=
  classify J b fun _ n e => stemChild n (fun h => no (compose (monoU h) e))

theorem largeShape (b : BinaryCode X) (ban : ¬ Enters tall X)
    (no : ¬ Enters (branch 1 1 1) X) : Classified K X := by
  apply classify K b
  intro Y n e
  rcases low n (fun h => ban (compose (monoU h) e)) with p|⟨b,c,bc,s⟩
  · exact .inl p
  by_cases pos : 1 ≤ b
  · exact (no (compose (monoU (compose (monoPair (monoPath pos)
      (monoPath (pos.trans bc))) s.1)) e)).elim
  have : b = 0 := by omega
  subst b
  exact .inr ⟨c,s⟩

#print axioms smallShape
#print axioms largeShape
end TreeThree.WeakQS
