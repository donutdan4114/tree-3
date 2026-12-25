import TreeThree.VectorWidth

/-! Two alphabet families separated by one six-vertex test.
Every member of the first family is binary. All children of the
second family have at most two vertices. Whichever alternative is
chosen works at every depth and for every finite letter count. -/

noncomputable section
namespace TreeThree.NestLetters
open TreeResearch RayShape
open ProfileTrees (E)
open GuardPair (fork forkSize)
variable {A B : Tree 1} {i l h k : Nat}

private theorem two (a : Fin 2) : a = 0 ∨ a = 1 := by revert a; decide

private def seed := fork (chain 2) (chain 1)

private theorem seedSize : seed.n = 6 := by simp [seed,forkSize]

private theorem both (size : B.n = 3) (p : E (chain 2) A) (s : E (bush 2) A) :
    E B A := by
  by_cases hb : E (bush 2) B
  · exact ProfileTrees.law.trans (TrioNext.reverse hb (by rw [bushSize,size])) s
  have e := pathOf hb
  rw [size] at e
  exact ProfileTrees.law.trans e p

private theorem seedSmall (size : B.n = 3) : E B seed :=
  both size (GuardPair.left _ _) (anyBush _ le_rfl)

private def deep : Nat → Nat → Tree 1
  | 0, h => fork (chain (h+1)) tip
  | i+1, h => up (deep i h)

private theorem deepSize (i h : Nat) : (deep i h).n = i+h+4 := by
  induction i with
  | zero => rw [deep,forkSize,tipSize,chainSize]; omega
  | succ i ih => rw [deep,upSize,ih]; omega

private theorem deepSmall (size : B.n = 3) (i h : Nat) : E B (deep i h) := by
  induction i with
  | zero =>
    rw [deep]
    apply both size _ (anyBush _ le_rfl)
    exact align (fun _ => 0) (fun {_ _} _ => Subsingleton.elim _ _)
      (fun _ => chainMono (show 1 ≤ h+1 by omega))
  | succ i ih =>
    rw [deep]
    exact ProfileTrees.law.trans ih (upIn _)

private theorem deepTest (i h : Nat) : E (deep i 0) (deep i h) := by
  induction i with
  | zero =>
    rw [deep,deep]
    apply align id Function.injective_id
    intro a
    rcases two a with rfl|rfl
    · exact chainMono (show 1 ≤ h+1 by omega)
    · exact tipIn _
  | succ i ih =>
    rw [deep,deep]
    exact extend ih

private theorem deepIntoArm (i h : Nat) (a : Fin 2) :
    ¬ E (deep i 0) (![chain (h+1),tip] a) := by
  intro e
  have e' := ProfileTrees.law.trans (deepSmall (B:=bush 2) (by simp) i 0) e
  rcases two a with rfl|rfl
  · exact banFork _ e'
  · exact banFork 0 e'

private theorem deepLevels (h : Nat) (lt : i < l) : ¬ E (deep l 0) (deep i h) := by
  induction i generalizing l with
  | zero =>
    cases l with
    | zero => omega
    | succ l =>
      rw [deep,deep]
      intro e
      rcases project e with ⟨p,_,g⟩|⟨a,g⟩
      · exact deepIntoArm l h (p 0) (g 0)
      · exact deepIntoArm (l+1) h a g
  | succ i ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [deep,deep]
      exact fun e => ih (by omega : i < l) (GuardPair.down e)

private theorem deepAvoid (i h : Nat) : ¬ E seed (deep i h) := by
  induction i with
  | zero =>
    rw [deep]
    intro e
    rcases project e with ⟨p,inj,g⟩|⟨a,g⟩
    · have zero (a : Fin 2) : p a = 0 := by
        have s := ProfileTrees.mono (g a)
        by_contra ne
        have e : p a = 1 := (two (p a)).resolve_left ne
        rw [e] at s
        rcases two a with rfl|rfl <;> simp at s
      exact (by decide : (0:Fin 2) ≠ 1) (inj ((zero 0).trans (zero 1).symm))
    · have u := ProfileTrees.law.trans (seedSmall (B:=bush 2) (by simp)) g
      rcases two a with rfl|rfl
      · exact banFork _ u
      · exact banFork 0 u
  | succ i ih => rw [deep]; exact fun e => ih (GuardPair.dive e)

private theorem deepBinary (i h : Nat) : ¬ E (bush 3) (deep i h) := by
  induction i with
  | zero =>
    rw [deep]
    intro e
    rcases project e with ⟨p,inj,_⟩|⟨a,g⟩
    · have := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
      omega
    · have u := ProfileTrees.law.trans (anyBush _ (by decide : 2 ≤ 3)) g
      rcases two a with rfl|rfl
      · exact banFork _ u
      · exact banFork 0 u
  | succ i ih =>
    rw [deep]
    exact fun e => ih (SecondLift.branchDive (by decide : 2 ≤ 3) e)

private def branches (i h : Nat) (a : Fin ((i+1)+(h+1))) :=
  if a.val < i+1 then chain 1 else tip

private def broad (i h : Nat) := node (branches i h)

private theorem short (i h : Nat) (a) : (branches i h a).n ≤ 2 := by
  unfold branches
  split <;> simp

private theorem broadSize (i h : Nat) : (broad i h).n = 2*i+h+4 := by
  rw [broad,total,Fin.sum_univ_add]
  have r (a : Fin (h+1)) : branches i h (Fin.natAdd (i+1) a) = tip := by
    simp [branches]
  have t (a : Fin (i+1)) : branches i h (Fin.castAdd (h+1) a) = chain 1 := by
    simp [branches]
  simp [r,t]
  omega

private theorem broadSmall (size : B.n = 3) (i h : Nat) : E B (broad i h) := by
  apply both size _ (anyBush _ (by omega : 2 ≤ (i+1)+(h+1)))
  apply align (fun _ => ⟨0,by omega⟩) (fun {_ _} _ => Subsingleton.elim _ _)
  intro j
  simpa [branches] using ProfileTrees.law.refl (chain 1)

private theorem broadTest (i h : Nat) : E (broad i 0) (broad i h) := by
  have le : (i+1)+(0+1) ≤ (i+1)+(h+1) := by omega
  apply align (Fin.castLE le) (fun {_ _} e =>
    Fin.ext (congrArg (Fin.val (n:=(i+1)+(h+1))) e))
  intro j
  exact ProfileTrees.law.refl _

private theorem broadLevels (h : Nat) (lt : i < l) : ¬ E (broad l 0) (broad i h) := by
  intro e
  rcases project e with ⟨p,inj,g⟩|⟨a,g⟩
  · let f (a : Fin (l+1)) := Fin.castAdd 1 a
    have before (a : Fin (l+1)) : (p (f a)).val < i+1 := by
      by_contra ne
      have u := ProfileTrees.mono (g (f a))
      have r : branches i h (p (f a)) = tip := if_neg ne
      have t : branches l 0 (f a) = chain 1 := if_pos a.isLt
      rw [r,t,chainSize,tipSize] at u
      omega
    let q (a : Fin (l+1)) : Fin (i+1) := ⟨_,before a⟩
    have qi : Function.Injective q := by
      intro a b eq
      have e : p (f a) = p (f b) := Fin.ext (congrArg (Fin.val (n:=i+1)) eq)
      exact Fin.ext (congrArg (Fin.val (n:=l+1+1)) (inj e))
    have := NativeChildren.finiteInjection q (fun _ _ => @qi _ _)
    omega
  · have u : (broad l 0).n ≤ 2 := (ProfileTrees.mono g).trans (short i h a)
    rw [broadSize] at u
    omega

private theorem broadAvoid (i h : Nat) : ¬ E seed (broad i h) := by
  intro e
  rcases project e with ⟨p,_,g⟩|⟨a,g⟩
  · have u : (chain 2).n ≤ 2 := (ProfileTrees.mono (g 0)).trans (short i h (p 0))
    rw [chainSize] at u
    omega
  · have u : seed.n ≤ 2 := (ProfileTrees.mono g).trans (short i h a)
    rw [seedSize] at u
    omega

private theorem broadMiss (big : 8 ≤ A.n) (absent : ¬ E (bush 3) A)
    (i h : Nat) : ¬ E A (broad i h) := by
  intro e
  obtain ⟨d,f,_,v,s⟩ := split A
  have le : d ≤ 2 := by
    by_contra! ne
    exact absent (ProfileTrees.law.trans (anyBush f (by omega)) v)
  rcases project (ProfileTrees.law.trans v e) with ⟨p,_,g⟩|⟨a,g⟩
  · have t (a) : (f a).n ≤ 2 := (ProfileTrees.mono (g a)).trans (short i h (p a))
    have b : ∑ a, (f a).n ≤ ∑ _ : Fin d, 2 := Finset.sum_le_sum (fun a _ => t a)
    simp at b
    rw [total] at s
    omega
  · have u := (ProfileTrees.mono g).trans (short i h a)
    omega

/-- For a fixed tree containing the three-leaf star we may choose the
binary alphabet at all levels. This keeps high-degree tests absent. -/
theorem binaryAlphabet (hit : E (bush 3) A) :
    ∃ Q : Tree 1, ∃ R : Nat → Tree 1, ∃ C : Nat → Nat → Tree 1,
      Q.n = 6 ∧
      (∀ B : Tree 1, B.n = 3 → E B Q ∧ ∀ i h, E B (C i h) ∧ E B (R i)) ∧
      (∀ i h, ¬ E (bush 3) (C i h)) ∧
      ∀ i h, (C i h).n ≤ 2*i+h+4 ∧ ¬ E A (C i h) ∧ E (R i) (C i h) ∧
        ¬ E Q (C i h) ∧ (∀ l, i < l → ¬ E (R l) (C i h)) ∧
        ∀ k < h, ¬ E (C i h) (C i k) := by
  refine ⟨seed,fun i => deep i 0,deep,seedSize,
    fun _ s => ⟨seedSmall s,fun i h => ⟨deepSmall s i h,deepSmall s i 0⟩⟩,deepBinary,?_⟩
  intro i h
  refine ⟨by rw [deepSize]; omega,
    fun e => deepBinary i h (ProfileTrees.law.trans hit e),
    deepTest i h,deepAvoid i h,fun _ lt => deepLevels h lt,?_⟩
  intro k lt e
  have a := ProfileTrees.mono e
  rw [deepSize,deepSize] at a
  omega

/-- Letters at the same level are separated by size. At different
levels they are separated by a test independent of the letter index.
All tests and the seed contain both three-vertex shapes. -/
theorem alphabetStrong (big : 8 ≤ A.n) :
    ∃ Q : Tree 1, ∃ R : Nat → Tree 1, ∃ C : Nat → Nat → Tree 1,
      Q.n = 6 ∧
      (∀ B : Tree 1, B.n = 3 → E B Q ∧ ∀ i h, E B (C i h) ∧ E B (R i)) ∧
      ∀ i h, (C i h).n ≤ 2*i+h+4 ∧ ¬ E A (C i h) ∧ E (R i) (C i h) ∧
        ¬ E Q (C i h) ∧ (∀ l, i < l → ¬ E (R l) (C i h)) ∧
        ∀ k < h, ¬ E (C i h) (C i k) := by
  by_cases hit : E (bush 3) A
  · obtain ⟨Q,R,C,sz,bothShapes,_,ok⟩ := binaryAlphabet hit
    exact ⟨Q,R,C,sz,bothShapes,ok⟩
  · refine ⟨seed,fun i => broad i 0,broad,seedSize,
      fun _ s => ⟨seedSmall s,fun i h => ⟨broadSmall s i h,broadSmall s i 0⟩⟩,?_⟩
    intro i h
    refine ⟨(broadSize i h).le,broadMiss big hit i h,broadTest i h,broadAvoid i h,
      fun _ lt => broadLevels h lt,?_⟩
    intro k lt e
    have a := ProfileTrees.mono e
    rw [broadSize,broadSize] at a
    omega

theorem alphabet (big : 8 ≤ A.n) :
    ∃ Q : Tree 1, ∃ R : Nat → Tree 1, ∃ C : Nat → Nat → Tree 1,
      Q.n = 6 ∧ ∀ i h, (C i h).n ≤ 2*i+h+4 ∧ ¬ E A (C i h) ∧ E (R i) (C i h) ∧
        ¬ E Q (C i h) ∧ (∀ l, i < l → ¬ E (R l) (C i h)) ∧
        ∀ k < h, ¬ E (C i h) (C i k) := by
  obtain ⟨Q,R,C,sz,_,ok⟩ := alphabetStrong big
  exact ⟨Q,R,C,sz,ok⟩

#print axioms binaryAlphabet
#print axioms alphabetStrong
#print axioms alphabet
end TreeThree.NestLetters
end
