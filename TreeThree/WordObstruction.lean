import TreeThree.StarObstruction

/-! A reflecting replay on the large-star class avoiding an elongated
leaf cannot use even arbitrary words of uniformly degree-bounded
avoiders.  The letters may individually miss the smaller star. -/
noncomputable section
namespace TreeThree.WordObstruction
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize chain chainSize tip tipSize project)
open GuardPair (fork forkSize left right)
open StarForms (Elong)
open StarObstruction (Domain)
variable {d b : Nat} {T U B : Tree 1} {xs ys : List (Tree 1)}

def spine (B : Tree 1) : List (Tree 1) → Tree 1
  | [] => B
  | T::xs => fork T (spine B xs)

theorem endIn (B : Tree 1) (xs : List (Tree 1)) : E B (spine B xs) := by
  induction xs with
  | nil => exact ProfileTrees.law.refl _
  | cons T xs ih => exact ProfileTrees.law.trans ih (right _ _)

theorem back (side : ∀ V ∈ ys, ¬ E B V) (h : E (spine B xs) (spine B ys)) :
    List.SublistForall₂ E xs ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons T xs =>
      have le := ProfileTrees.mono h
      have lo := ProfileTrees.mono (endIn B xs)
      rw [spine,spine,forkSize] at le
      omega
  | cons V ys ih =>
    cases xs with
    | nil => exact .nil
    | cons T xs =>
      have tail := fun Z m => side Z (List.mem_cons_of_mem V m)
      have no := side V List.mem_cons_self
      have base := endIn B (T::xs)
      rw [spine] at base
      rw [spine,spine] at h
      have two : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
      rcases project h with ⟨f,inj,e⟩|⟨j,e⟩
      · have a := e 0
        have b := e 1
        rcases two (f 1) with v|v
        · rw [v] at b
          exact (no (ProfileTrees.law.trans (endIn B xs) b)).elim
        have z := (two (f 0)).resolve_right (fun e =>
          (by decide : (0:Fin 2) ≠ 1) (inj (e.trans v.symm)))
        rw [z] at a
        rw [v] at b
        exact .cons a (ih tail b)
      rcases two j with rfl|rfl
      · exact (no (ProfileTrees.law.trans base e)).elim
      exact .cons_right (ih tail e)

private theorem forkMiss {f : Fin b → Tree 1} (hb : 2 < b)
    (a : ¬ E (RayShape.node f) T) (u : ¬ E (RayShape.node f) U) :
    ¬ E (RayShape.node f) (fork T U) := by
  intro h
  rcases project h with ⟨p,inj,_⟩|⟨j,e⟩
  · exact Nat.not_le_of_lt hb (NativeChildren.finiteInjection p (fun _ _ => @inj _ _))
  rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) j with rfl|rfl
  · exact a e
  exact u e

theorem starMiss (hd : 3 ≤ d) (b : Nat) : ¬ E (Elong d) (bush b) := by
  intro h
  rcases project h with ⟨p,_,s⟩|⟨j,e⟩
  · have le : (chain 1).n ≤ tip.n := ProfileTrees.mono (s 0)
    simp at le
  have le : (Elong d).n ≤ tip.n := ProfileTrees.mono e
  rw [StarForms.elongatedSize (by omega),bushSize,tipSize] at le
  omega

theorem closed (hd : 3 ≤ d) (big : d ≤ b) (clear : ∀ T ∈ xs, ¬ E (Elong d) T) :
    Domain d (spine (bush b) xs) := by
  refine ⟨ProfileTrees.law.trans (StarWarm.more big) (endIn _ _),?_⟩
  induction xs with
  | nil => exact starMiss hd b
  | cons T xs ih =>
    exact forkMiss (b:=d-1+1) (f:=StarWarm.arms (d-1) (chain 1)) (by omega)
      (clear T List.mem_cons_self) (ih (fun y m => clear y (List.mem_cons_of_mem _ m)))

theorem bounded (hb : 3 ≤ b) (lo : ∀ T ∈ xs, ¬ E (bush b) T) :
    ¬ E (bush (b+1)) (spine (bush b) xs) := by
  induction xs with
  | nil =>
    intro e
    have h : (bush (b+1)).n ≤ (bush b).n := ProfileTrees.mono e
    simp at h
  | cons T xs ih =>
    have a := fun e => lo T List.mem_cons_self
      (ProfileTrees.law.trans (StarWarm.more (Nat.le_succ b)) e)
    exact forkMiss (b:=b+1) (f:=fun _ => tip) (by omega) a
      (ih (fun y m => lo y (List.mem_cons_of_mem _ m)))

theorem obstruction (hd : 3 ≤ d) (hb : d ≤ b) (f : Tree 1 → List (Tree 1))
    (avoid : ∀ T, Domain d T → ∀ V ∈ f T, ¬ E (Elong d) V)
    (reflect : ∀ T U, Domain d T → Domain d U → List.SublistForall₂ E (f T) (f U) → E T U) :
    ∃ T, Domain d T ∧ ∃ V ∈ f T, E (bush b) V := by
  by_contra! miss
  have seed : Domain d (bush (b+1)) := ⟨StarWarm.more (by omega),starMiss hd _⟩
  obtain ⟨T,a,e⟩ := StarObstruction.returns (StandardTree.friedmanKruskal 1) seed
    (fun U => spine (bush b) (f U))
    (fun U h => closed hd hb (avoid U h))
    (fun U V p q e => reflect U V p q (back (miss V q) e))
  exact bounded (hd.trans hb) (miss T a) e

#print axioms endIn
#print axioms back
#print axioms starMiss
#print axioms closed
#print axioms bounded
#print axioms obstruction
end TreeThree.WordObstruction
end
