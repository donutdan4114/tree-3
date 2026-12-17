import SmallTreeCalibration
import Mathlib.Data.Fintype.Card

namespace FiniteCalibration
open TreeResearch StandardTree GlobalExchange NativeChildren
open BinaryNative (top whole)
open NativeBranches (real)
open NativeComb (leaf)
open SortedFans (cherry path3 edgeTree)

/-- With zero available colours there is no nonempty native tree. -/
theorem TREE_one : TREE 1=1 := by
  rw [OpeningEquivalence.exactOpening 0]
  obtain ⟨⟨xs,_,_,len⟩,_⟩ := peakSpec 2 (fun _ : Tree 0 => True)
  cases xs with
  | nil => simp at len; omega
  | cons T xs => exact (T.colour ⟨0,T.nonempty⟩).elim0

theorem peak_two : peak 2 (fun _ : Tree 1 => True)=2 := by
  have e := OpeningEquivalence.exactOpening 1
  rw [SmallTreeCalibration.TREE_two] at e
  omega

open BinarySpine (TreePoint)
open NativeGraft (comp)

private theorem inverse {S T : Tree 1} (sz : S.n=T.n) (h : Nonempty (Embedding S T)) : Nonempty (Embedding T S) := by
  obtain ⟨f⟩ := h
  letI : Finite (Fin S.n) := .intro (Equiv.refl _)
  have inj : Function.Injective f.f := fun _ _ h => f.inj h
  let g : Fin S.n ≃ Fin T.n := Equiv.ofBijective f.f ⟨inj,(Finite.injective_iff_surjective_of_equiv (finCongr sz)).mp inj⟩
  refine ⟨⟨g.symm,(fun h => g.symm.injective h),fun _ => Subsingleton.elim _ _,?_⟩⟩
  intro x y
  apply g.injective
  rw [g.apply_symm_apply]
  have e := f.infimum (g.symm x) (g.symm y)
  change g _=T.meet (g _) (g _) at e
  simpa using e.symm

private theorem pathOrder (p r : TreePoint) (ap : ¬Below (top (real cherry)) p)
    (ar : ¬Below (top (real cherry)) r) (sz : mass p≤mass r) : Below p r := by
  have pne : ¬2≤(branches p).length := fun h => ap (ChartBranches.cherryIn p h)
  have rne : ¬2≤(branches r).length := fun h => ar (ChartBranches.cherryIn r h)
  cases ep : branches p with
  | nil => exact comp (ChartBranches.leafOut p (by simp [ep])) (ChartBranches.leafIn _)
  | cons i tail =>
    have h : tail=[] := by apply List.length_eq_zero_iff.mp; simpa [ep] using pne
    subst tail
    have ps := split p; simp [ep] at ps
    cases er : branches r with
    | nil => have rs := split r; simp [er] at rs; have := positive (pointAt p i); omega
    | cons j tail =>
      have h : tail=[] := by apply List.length_eq_zero_iff.mp; simpa [er] using rne
      subst tail
      have rs := split r; simp [er] at rs
      have ip (k : Branch p) : k=i := by have := inBranches p k; simpa [ep] using this
      apply glue (Subsingleton.elim _ _) (fun _ => j) (fun a b _ => (ip a).trans (ip b).symm)
      intro k; rw [ip k]
      apply pathOrder (pointAt p i) (pointAt r j)
      · exact fun e => ap (comp e (ChartBranches.region p i.val i.property.1))
      · exact fun e => ar (comp e (ChartBranches.region r j.val j.property.1))
      · omega
termination_by mass p
decreasing_by exact smaller p i

private theorem starLeaves (p : TreePoint) (avoid : ¬Below (top (real path3)) p) (i : Branch p) : mass (pointAt p i)=1 := by
  have h : (branches (pointAt p i)).length=0 := by
    by_contra z; exact avoid (ChartBranches.pathIn i (by omega))
  have h' := split (pointAt p i); simpa [List.length_eq_zero_iff.mp h] using h'

private theorem starMass (p : TreePoint) (avoid : ¬Below (top (real path3)) p) : mass p=1+(branches p).length := by
  rw [split]; congr 1
  have eq : (branches p).map (fun i => mass (pointAt p i))=(branches p).map (fun _ => 1) :=
    List.map_congr_left (fun i _ => starLeaves p avoid i)
  rw [eq,List.map_const']; simp [List.sum_replicate_nat]

private theorem starOrder (p r : TreePoint) (ap : ¬Below (top (real path3)) p)
    (ar : ¬Below (top (real path3)) r) (sz : mass p≤mass r) : Below p r := by
  have plen := starMass p ap; have rlen := starMass r ar
  let ix (i : Branch p) : Fin (branches r).length := ⟨(index p i).val,by have := (index p i).isLt; omega⟩
  apply glue (Subsingleton.elim _ _) (fun i => (branches r).get (ix i))
  · intro i j e; exact BinaryClassification.indexInj p (congrArg (fun k : Fin (branches r).length => k.val) (getInj (branchesNodup r) e))
  · intro i; exact comp (NativeChartExtraction.leafIso _ (starLeaves p ap i)).1 (ChartBranches.leafIn _)

private theorem smallClass (S : Tree 1) (size : S.n≤3) :
    Nonempty (Embedding S (real cherry)) ∨ Nonempty (Embedding S (real path3)) := by
  by_cases one : S.n=1
  · left; obtain ⟨a⟩ := SmallTreeCalibration.smallOne one; obtain ⟨b⟩ := SmallTreeCalibration.containsLeaf (real cherry); exact ⟨b.comp a⟩
  by_cases two : S.n=2
  · left; obtain ⟨a⟩ := SmallTreeCalibration.two two; obtain ⟨b⟩ := (NativeBranches.exact ..).mp SortedFans.edgeCherry; exact ⟨b.comp a⟩
  have pos := S.nonempty
  have eq : S.n=3 := by omega
  rcases ChartBranches.bigObstruction (top S) (by rw [full,eq]) with h|h
  · exact Or.inl (inverse (show (real cherry).n=S.n by rw [eq]; rfl) (whole.mp h))
  · exact Or.inr (inverse (show (real path3).n=S.n by rw [eq]; rfl) (whole.mp h))

private theorem lengthBound (xs : List (Tree 1)) (t max : Nat) (play : TreeLegal t xs)
    (order : ∀ S∈xs, ∀ T∈xs, S.n≤T.n → Nonempty (Embedding S T)) (cap : ∀ S∈xs,S.n≤max) : xs.length≤max := by
  induction xs generalizing t max with
  | nil => simp
  | cons S xs ih =>
    have first := cap S List.mem_cons_self
    have smaller (T) (ht : T∈xs) : T.n<S.n := by
      apply Nat.lt_of_not_ge; intro le
      exact play.2.1 T ht (order S List.mem_cons_self T (List.mem_cons_of_mem _ ht) le)
    have tail := ih (t+1) (S.n-1) play.2.2 (fun A h B k => order A (List.mem_cons_of_mem _ h) B (List.mem_cons_of_mem _ k))
      (fun T ht => by have := smaller T ht; omega)
    have := S.nonempty; simp; omega

private theorem upperThree (xs : List (Tree 1)) (play : TreeLegal 3 xs) : xs.length≤5 := by
  cases xs with
  | nil => simp
  | cons S xs =>
    have residual (Q : NativeComb.Mono) (bound : Nonempty (Embedding S (real Q))) (T : Tree 1) (ht : T∈xs) :
        ¬Below (top (real Q)) (top T) := by
      intro cmp; obtain ⟨a⟩ := bound; obtain ⟨b⟩ := whole.mp cmp; exact play.2.1 T ht ⟨b.comp a⟩
    have order : ∀ A∈xs, ∀ B∈xs, A.n≤B.n → Nonempty (Embedding A B) := by
      intro A a B b le
      have sz : mass (top A)≤mass (top B) := by simpa [full] using le
      rcases smallClass S play.1 with h|h
      · exact whole.mp (pathOrder _ _ (residual _ h A a) (residual _ h B b) sz)
      · exact whole.mp (starOrder _ _ (residual _ h A a) (residual _ h B b) sz)
    cases xs with
    | nil => simp
    | cons T ts =>
      have fee := play.2.2.1
      have cap (U) (hu : U∈T::ts) : U.n≤4 := by
        rcases List.mem_cons.mp hu with rfl|h; exact fee
        by_contra no
        exact play.2.2.2.1 U h (order T List.mem_cons_self U hu (by omega))
      have := lengthBound (T::ts) 4 4 play.2.2 order cap
      simpa only [List.length_cons] using Nat.succ_le_succ this

private theorem falling (xs : List (Tree 1)) (t : Nat) (fee : ∀ T∈xs,T.n≤t)
    (desc : xs.Pairwise (fun S T => T.n<S.n)) : TreeLegal t xs := by
  induction xs generalizing t with
  | nil => trivial
  | cons S xs ih =>
    obtain ⟨all,rest⟩ := List.pairwise_cons.mp desc
    refine ⟨fee S List.mem_cons_self,?_,ih _ (fun T h => Nat.le_succ_of_le (fee T (List.mem_cons_of_mem _ h))) rest⟩
    rintro T ht ⟨f⟩; have cap := finiteInjection f.f (fun _ _ h => f.inj h); exact (Nat.not_le_of_lt (all T ht)) cap

/-- A three-vertex fork, followed by paths on four, three, two and one vertices. -/
private theorem fiveSteps : ∃ xs : List (Tree 1), TreeLegal 3 xs ∧ xs.length=5 := by
  let P (k : Nat) := real (MarkerRank.stem k leaf)
  let Q := real (CompilerMarkers.marker 2 1)
  have sz (k) : (P k).n=k+1 := MarkerRank.stemSize k leaf
  have no (k) : ¬Nonempty (Embedding Q (P k)) := by
    intro e
    have h := (MarkerRank.throughStem (d:=2) (by decide) 0 k leaf).mp ((NativeBranches.exact ..).mpr e)
    have small := CompilerMarkers.embSize h
    exact (by decide : ¬3≤1) small
  refine ⟨[Q,P 3,P 2,P 1,P 0],⟨by decide,?_,falling _ _ ?_ ?_⟩,rfl⟩
  · intro T h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> exact no _
  · intro T h; simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> rw [sz] <;> decide
  · simp [List.pairwise_cons,sz]

theorem peak_three : peak 3 (fun _ : Tree 1 => True)=5 := by
  obtain ⟨⟨xs,ok,_,len⟩,bound⟩ := peakSpec 3 (fun _ : Tree 1 => True)
  obtain ⟨ys,good,five⟩ := fiveSteps
  have ub := upperThree xs ok
  have lb := bound _ good (fun _ _ => trivial)
  omega

#print axioms TREE_one
#print axioms peak_two
#print axioms peak_three
end FiniteCalibration
