import TreeThree.JointBridge

/-! Two choices for a star with n extra leaves. At each n the first
choice cannot enter the second. Different n are separated by size. -/
noncomputable section
namespace TreeThree.ChoiceArm
open TreeResearch
open ProfileTrees (E)
open RayShape (node tip bush up chain upIn upSize tipSize bushSize chainSize project)
open StarWarm (A B J noSmall)
open UnaryWarm (bSize jSize)
open GuardPair (fork forkSize left)
variable {k n m : Nat} {b c : Bool}

def χ (k : Nat) : Nat → Bool → Tree 1
  | 0, false => up (B k)
  | 0, true => B k
  | n+1, false => fork (B k) (chain (n+1))
  | 1, true => fork (B k) tip
  | n+2, true => fork (B k) (fork (chain n) tip)

private theorem sizes (k n b) :
    (n = 0 ∧ k+3 ≤ (χ k n b).n ∧ (χ k n b).n ≤ k+4) ∨
    (n = 1 ∧ k+5 ≤ (χ k n b).n ∧ (χ k n b).n ≤ k+6) ∨
    (2 ≤ n ∧ (χ k n b).n = k+n+5) := by
  match n with
  | 0 => left; cases b <;> simp [χ,bSize]; omega
  | 1 => right; left; cases b <;> simp [χ,forkSize,bSize] <;> omega
  | _+2 => right; right; cases b <;> simp [χ,forkSize,bSize] <;> omega

theorem price (k n b) : (χ k n b).n ≤ (bush (k+2+n)).n+2 := by
  rw [bushSize]
  have := sizes k n b
  omega

theorem reflect (e : E (χ k n b) (χ k m c)) : n ≤ m := by
  have := ProfileTrees.mono e
  have := sizes k n b
  have := sizes k m c
  omega

theorem separate (k n : Nat) : ¬ E (χ k n false) (χ k n true) := by
  match n with
  | 0 => exact noSmall (by rw [χ,χ,upSize]; omega)
  | 1 => exact noSmall (by simp [χ,forkSize])
  | n+2 =>
    intro e
    have sub : E (chain (n+2)) (fork (chain n) tip) := GuardPair.cancel e
    have eq : (chain (n+2)).n = (fork (chain n) tip).n := by
      rw [chainSize,forkSize,chainSize,tipSize]
      omega
    have bad : 2 ≤ 1 := RayShape.arity (TrioNext.reverse sub eq) eq.le
    omega

theorem fits (k n b) : E (B k) (χ k n b) := by
  match n,b with
  | 0,false => exact upIn _
  | 0,true => exact ProfileTrees.law.refl _
  | _+1,false => rw [χ]; exact left _ _
  | 1,true => exact left _ _
  | _+2,true => exact left _ _

private theorem noPath (hk : 6 ≤ k) (n : Nat) : ¬ E (A k) (chain n) :=
  fun e => RayShape.banFork _ (ProfileTrees.law.trans
    (StarWarm.more (by omega : 2 ≤ k+1)) e)

private theorem noFork (hk : 6 ≤ k) (n : Nat) : ¬ E (A k) (fork (chain n) tip) := by
  intro e
  rcases project e with ⟨p,inj,_⟩|⟨j,h⟩
  · have : k+1 ≤ 2 := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl
  · exact noPath hk n h
  exact noPath hk 0 h

/-- Even the two choices at zero fit a fork whose only high arm is B. -/
private theorem cover (hk : 6 ≤ k) (n b) :
    ∃ T, ¬ E (A k) T ∧ E (χ k n b) (fork (B k) T) := by
  match n,b with
  | 0,false =>
    refine ⟨tip,noPath hk 0,?_⟩
    exact RayShape.align (fun _ => 0) (fun {_ _} _ => Subsingleton.elim _ _)
      (fun _ => ProfileTrees.law.refl _)
  | 0,true => exact ⟨tip,noPath hk 0,left _ _⟩
  | n+1,false =>
    rw [χ]
    exact ⟨_,noPath hk (n+1),ProfileTrees.law.refl _⟩
  | 1,true => exact ⟨tip,noPath hk 0,ProfileTrees.law.refl _⟩
  | n+2,true => exact ⟨_,noFork hk n,ProfileTrees.law.refl _⟩

private theorem onlyB {S T : Tree 1} {i : Fin 2} (miss : ¬ E (A k) T)
    (high : E (A k) S) (e : E S (![B k,T] i)) : E S (B k) := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl|rfl
  · exact e
  exact (miss (ProfileTrees.law.trans high e)).elim

private theorem wide {d : Nat} {f : Fin d → Tree 1} (hk : 6 ≤ k) (hd : 2 < d)
    (high : E (A k) (node f)) (ban : ¬ E (node f) (B k)) :
    ¬ E (node f) (χ k n b) := by
  obtain ⟨T,miss,h⟩ := cover hk n b
  intro e
  rcases project (ProfileTrees.law.trans e h) with ⟨p,inj,_⟩|⟨j,u⟩
  · exact not_le_of_gt hd (NativeChildren.finiteInjection p (fun _ _ => @inj _ _))
  exact ban (onlyB miss high u)

theorem noBig (hk : 6 ≤ k) : ¬ E (bush (k+3)) (χ k n b) :=
  wide hk (by omega) (StarWarm.more (by omega))
    (noSmall (T:=bush (k+3)) (by rw [bushSize,bSize]; omega))

theorem noTriple (hk : 6 ≤ k) : ¬ E (node ![B k,tip,tip]) (χ k n b) := by
  apply wide hk (by decide)
  · exact ProfileTrees.law.trans (StarWarm.fitsA _) (RayShape.child ![B k,tip,tip] 0)
  exact noSmall (RayShape.smaller ![B k,tip,tip] 0)

theorem noJ (hk : 6 ≤ k) : ¬ E (J k) (χ k n b) :=
  wide hk (by omega) (StarWarm.high _ _) (fun e =>
    (MixedWarm.kitX hk).bn (TrioNext.reverse e (by rw [jSize,bSize])))

theorem noUpA (hk : 6 ≤ k) : ¬ E (up (up (A k))) (χ k n b) := by
  obtain ⟨T,miss,h⟩ := cover hk n b
  intro e
  apply StarWarm.notXA k
  rcases project (ProfileTrees.law.trans e h) with ⟨_,_,u⟩|⟨j,u⟩
  · exact onlyB miss (upIn _) (u 0)
  exact onlyB miss (upIn _) (ProfileTrees.law.trans (upIn _) u)

theorem noUpB (hk : 6 ≤ k) : ¬ E (up (up (B k))) (χ k n b) :=
  fun e => noUpA hk (ProfileTrees.law.trans
    (RayShape.extend (RayShape.extend (StarWarm.fitsA _))) e)

#print axioms price
#print axioms reflect
#print axioms separate
#print axioms fits
#print axioms noBig
#print axioms noTriple
#print axioms noJ
#print axioms noUpA
#print axioms noUpB
end TreeThree.ChoiceArm
end
