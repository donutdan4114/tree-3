import TreeThree.UpperStepsBase

/-! Avoiding a branching parent over E forces a unary parent.
At the one-unit opening this leaves exactly two shapes to compare. -/
noncomputable section
namespace TreeThree.UpperSteps
open TreeResearch GlobalExchange
open ProfileTrees (E)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (top mid)
open LeastUpper (Fixed Game Above)
open MiddleSingle (Large Single line)
open MiddlePacket (R)
variable {k s r t n i j : Nat} {L C D W T V U T' V' : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}
variable {P : Tree 1 → Prop}
open GuardPair (fork forkSize)
open RayShape (node up upSize tip bush upIn tipIn bushSize tipSize project)
open LeastUpper (Cover Domain)
open MiddleCut (Strict start)
open StarWarm (more)

theorem childOver {d : Nat} {f : Fin d → Tree 1} (e : E (up W) (node f)) :
    ∃ i, E W (f i) := by
  rcases project e with ⟨p,_,a⟩|⟨i,h⟩
  · exact ⟨p 0,a 0⟩
  exact ⟨i,ProfileTrees.law.trans (upIn _) h⟩

theorem unary (e : E (up L) W) (n : ¬ E (fork L tip) W) :
    ∃ V, E L V ∧ E W (up V) ∧ E (up V) W ∧ W.n = V.n+1 := by
  obtain ⟨d,f,l,r,sz⟩ := RayShape.split W
  obtain ⟨i,m⟩ := childOver (ProfileTrees.law.trans e l)
  have same (j : Fin d) : i = j := by
    by_contra diff
    apply n
    apply ProfileTrees.law.trans _ r
    apply RayShape.align (f:=![L,tip]) ![i,j]
    · intro x y p
      rcases (by decide : ∀ a : Fin 2, a=0 ∨ a=1) x with rfl|rfl <;>
        rcases (by decide : ∀ a : Fin 2, a=0 ∨ a=1) y with rfl|rfl
      · rfl
      · exact (diff p).elim
      · exact (diff p.symm).elim
      rfl
    intro x
    rcases (by decide : ∀ a : Fin 2, a=0 ∨ a=1) x with rfl|rfl
    · exact m
    exact tipIn _
  have a : E (node f) (up (f i)) := by
    apply RayShape.align (fun _ => 0) (fun {x y} _ => (same x).symm.trans (same y))
    intro j
    rw [←same j]
    exact ProfileTrees.law.refl _
  have b : E (up (f i)) (node f) :=
    RayShape.align (fun _ => i) (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => ProfileTrees.law.refl _)
  refine ⟨_,m,ProfileTrees.law.trans l a,ProfileTrees.law.trans b r,?_⟩
  have h := le_antisymm (ProfileTrees.mono a) (ProfileTrees.mono b)
  rw [sz,h,upSize]
  omega

theorem deep (hk : 6 ≤ k) (w : After k W) (l : (up (B k)).n < W.n)
    (m : ¬ E (fork (B k) tip) W) :
    ∃ V, After k V ∧ E W (up V) ∧ E (up V) W ∧ W.n = V.n+1 := by
  obtain ⟨V,p,a,b,z⟩ := unary w.2.2 m
  have e := ProfileTrees.law.trans (upIn _) b
  rw [upSize] at l
  exact ⟨V,afterOf hk ⟨p,fun h => w.1.2 (ProfileTrees.law.trans h e)⟩
    (by omega) (fun h => w.2.1 (ProfileTrees.law.trans h e)),a,b,z⟩

theorem choices (hk : 6 ≤ k) (w : Cover (up (B k)) (After k) W) :
    (E W (fork (B k) tip) ∧ E (fork (B k) tip) W) ∨
    (E W (up (up (B k))) ∧ E (up (up (B k))) W) := by
  have sz := w.2
  by_cases m : E (fork (B k) tip) W
  · exact .inl ⟨TrioNext.reverse m (by rw [forkSize,tipSize,sz,upSize]),m⟩
  obtain ⟨V,v,_,b,_⟩ := deep hk w.1 (by omega) m
  have e := ProfileTrees.law.trans (RayShape.extend v.2.2) b
  exact .inr ⟨TrioNext.reverse e (by rw [sz,upSize]; omega),e⟩

#print axioms childOver
#print axioms unary
#print axioms deep
#print axioms choices
end TreeThree.UpperSteps
end
