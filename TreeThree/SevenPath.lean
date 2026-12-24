import TreeThree.MixedDelay

/-! Code trees avoiding the one-edge extension of the larger star.
The same code handles the ordinary middle arms. At a leaf use the
smaller star. At a high root, all children are leaves and the arity
is recorded by the path length in a terminal of fixed arity. -/
noncomputable section
namespace TreeThree.SevenPath
open TreeResearch
open ProfileTrees (E)
open RayShape (node project child smaller align tip bush up chain tipIn anyBush bushSize
  tipSize total chainSize banFork)
open StarWarm (graft arms price high more)
variable {k m n j : Nat} {T U V W X Y : Tree 1}

local notation "A" => (bush (k+1))
local notation "B" => (bush (k+2))
local notation "Z" => (bush (k+3))
local notation "F" => (graft (k+1) (chain 1))

def pair (k : Nat) := node (Fin.cons (chain 1) (arms k (chain 1)))
def split (k : Nat) := graft (k+1) (bush 2)

theorem pairSize (k : Nat) : (pair k).n = k+5 := by
  simp [pair,total,arms,Fin.sum_univ_succ]
  omega

theorem splitSize (k : Nat) : (split k).n = k+5 := by
  rw [split,price,bushSize]

theorem pairHigh (k : Nat) : E (bush (k+2)) (pair k) := anyBush _ le_rfl

theorem splitHigh (k : Nat) : E (bush (k+2)) (split k) := high _ _

private theorem pairMiss (ban : ¬ E B U) : ¬ E (pair k) (graft (k+1) U) := by
  intro e
  rcases project e with ⟨p,inj,s⟩|⟨j,g⟩
  · have only {i} (a : E (chain 1) (arms (k+1) U i)) : i = 0 := by
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact (StarWarm.noSmall (T:=chain 1) (U:=tip) (by simp) a).elim
    have a := only (s 0)
    have b := only (s (Fin.succ (0 : Fin (k+1))))
    exact Fin.succ_ne_zero _ (inj (b.trans a.symm))
  have l := ProfileTrees.law.trans (pairHigh k) g
  cases j using Fin.cases with
  | zero => exact ban l
  | succ _ => exact ban (ProfileTrees.law.trans l (tipIn _))

theorem noPair (n : Nat) : ¬ E (pair k) (graft (k+1) (chain n)) :=
  pairMiss (fun e => banFork n (ProfileTrees.law.trans (more (by omega)) e))

theorem noSplit (n : Nat) : ¬ E (split k) (graft (k+1) (chain n)) :=
  fun e => banFork n (StarWarm.reflect e)

theorem noPairSplit (h : 1 ≤ k) : ¬ E (pair k) (split k) :=
  pairMiss (StarWarm.smallNo (by rw [bushSize]; omega))

private theorem missNode {f : Fin m → Tree 1} {g : Fin n → Tree 1} (small : m < n)
    (miss : ∀ i, ¬ E (node g) (f i)) : ¬ E (node g) (node f) := by
  intro e
  rcases project e with ⟨p,inj,_⟩|⟨j,a⟩
  · exact (not_le_of_gt small) (NativeChildren.finiteInjection p (fun _ _ => @inj _ _))
  exact miss j a

private theorem noAbove (h : 1 ≤ k) (n : Nat) : ¬ E (up A) (graft (k+1) (chain n)) := by
  have ban : ¬ E A (chain n) := fun e =>
    banFork n (ProfileTrees.law.trans (more (by omega)) e)
  have dive {i} (a : E A (arms (k+1) (chain n) i)) : False := by
    cases i using Fin.cases with
    | zero => exact ban a
    | succ _ => exact ban (ProfileTrees.law.trans a (tipIn _))
  intro e
  rcases project e with ⟨_,_,s⟩|⟨_,a⟩
  · exact dive (s 0)
  exact dive (ProfileTrees.law.trans (RayShape.upIn _) a)

private inductive Code (k : Nat) : Tree 1 → Tree 1 → Prop where
  | leaf {T} (small : E T tip) : Code k T (bush (k+1))
  | terminal {m T} (big : k+2 ≤ m) (l : E T (bush m)) (r : E (bush m) T) :
      Code k T (graft (k+1) (chain (m-(k+1))))
  | branch {m T} {f g : Fin m → Tree 1} (pos : 0 < m) (low : m < k+2)
      (l : E T (node f)) (r : E (node f) T) (next : ∀ i, Code k (f i) (g i)) :
      Code k T (node g)

private theorem Code.has (c : Code k T U) : E A U := by
  induction c with
  | leaf => exact ProfileTrees.law.refl _
  | terminal => exact ProfileTrees.law.trans (more (by omega)) (high _ _)
  | @branch m _ f g pos _ _ _ _ ih =>
    exact ProfileTrees.law.trans (ih ⟨0,pos⟩) (child g _)

private theorem above {f : Fin m → Tree 1} (p : 0 < m) (h : ∀ i, E A (f i)) :
    E (up A) (node f) :=
  align (fun _ => ⟨0,p⟩) (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => h _)

private theorem Code.reflect (h : 1 ≤ k) (b : Code k Y V)
    (a : Code k X U) (e : E U V) : E X Y := by
  induction b generalizing X U with
  | leaf =>
    cases a with
    | leaf sm => exact ProfileTrees.law.trans sm (tipIn _)
    | terminal big _ _ =>
      have z := ProfileTrees.mono e
      rw [price,chainSize,bushSize] at z
      omega
    | branch pos _ _ _ next =>
      have z := ProfileTrees.mono (ProfileTrees.law.trans (above pos (fun i => (next i).has)) e)
      rw [RayShape.upSize] at z
      omega
  | @terminal n _ big _ tgt =>
    cases a with
    | leaf sm => exact ProfileTrees.law.trans sm (tipIn _)
    | terminal large src _ =>
      have z := ProfileTrees.mono (StarWarm.reflect e)
      rw [chainSize,chainSize] at z
      exact ProfileTrees.law.trans src (ProfileTrees.law.trans (more (by omega)) tgt)
    | branch pos _ _ _ next =>
      exact (noAbove h _ (ProfileTrees.law.trans (above pos (fun i => (next i).has)) e)).elim
  | @branch n Y f g _ low _ tgt _ ih =>
    have dive {j} (a : Code k X U) (e : E U (g j)) : E X Y :=
      ProfileTrees.law.trans (ih j a e) (ProfileTrees.law.trans (child f j) tgt)
    cases a with
    | leaf sm => exact ProfileTrees.law.trans sm (tipIn _)
    | terminal big l r =>
      rcases project e with ⟨p,inj,_⟩|⟨j,z⟩
      · exact (not_le_of_gt low (NativeChildren.finiteInjection p (fun _ _ => @inj _ _))).elim
      exact dive (.terminal big l r) z
    | branch pos lt src r next =>
      rcases project e with ⟨p,inj,t⟩|⟨j,z⟩
      · exact ProfileTrees.law.trans src (ProfileTrees.law.trans
          (align p inj (fun i => ih (p i) (next i) (t i))) tgt)
      exact dive (.branch pos lt src r next) z

private theorem Code.upper (a : Code k T U) : E B T ↔ E B U := by
  induction a with
  | @leaf T sm =>
    have l : ¬ E B T := fun e => StarWarm.smallNo (T:=tip) (by simp)
      (ProfileTrees.law.trans e sm)
    have r : ¬ E B A := StarWarm.smallNo (by rw [bushSize]; omega)
    exact iff_of_false l r
  | terminal big _ tgt =>
    exact iff_of_true (ProfileTrees.law.trans (more big) tgt) (high _ _)
  | @branch m T f g _ low src tgt _ ih =>
    constructor
    · intro e
      rcases project (ProfileTrees.law.trans e src) with ⟨p,inj,_⟩|⟨j,z⟩
      · exact (not_le_of_gt low (NativeChildren.finiteInjection p (fun _ _ => @inj _ _))).elim
      exact ProfileTrees.law.trans ((ih j).mp z) (child g j)
    intro e
    rcases project e with ⟨p,inj,_⟩|⟨j,z⟩
    · exact (not_le_of_gt low (NativeChildren.finiteInjection p (fun _ _ => @inj _ _))).elim
    exact ProfileTrees.law.trans ((ih j).mpr z) (ProfileTrees.law.trans (child f j) tgt)

private theorem Code.markers (a : Code k T U) :
    ¬ E Z U ∧ ¬ E (pair k) U ∧ ¬ E (split k) U := by
  induction a with
  | leaf =>
    have r : ¬ E B A := StarWarm.smallNo (by rw [bushSize]; omega)
    exact ⟨fun e => r (ProfileTrees.law.trans (more (by omega)) e),
      fun e => r (ProfileTrees.law.trans (pairHigh k) e),
      fun e => r (ProfileTrees.law.trans (splitHigh k) e)⟩
  | terminal =>
    exact ⟨StarWarm.noLarger (fun e => banFork _ (ProfileTrees.law.trans (more (by omega)) e)),
      noPair _,noSplit _⟩
  | branch _ low _ _ _ ih =>
    exact ⟨missNode (by omega) (fun i => (ih i).1),
      missNode low (fun i => (ih i).2.1),missNode low (fun i => (ih i).2.2)⟩

private theorem Code.fee (a : Code k T U) : U.n ≤ (k+2)*T.n := by
  induction a with
  | @leaf T _ =>
    rw [bushSize]
    exact (by omega : 1+(k+1) ≤ k+2).trans (Nat.le_mul_of_pos_right _ T.nonempty)
  | terminal big _ tgt =>
    have z := ProfileTrees.mono tgt
    rw [bushSize] at z
    rw [price,chainSize]
    apply le_trans _ (Nat.mul_le_mul_right _ (by omega : 2 ≤ k+2))
    omega
  | @branch m T f g _ _ _ tgt _ ih =>
    apply le_trans _ (Nat.mul_le_mul_left _ (ProfileTrees.mono tgt))
    have u : (∑ i, (g i).n) ≤ (k+2) * (∑ i, (f i).n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => ih i
    rw [total,total,Nat.mul_add,Nat.mul_one]
    omega

private theorem terminalChildren {f : Fin m → Tree 1} (big : k+2 ≤ m)
    (miss : ¬ E F (node f)) : E (node f) (bush m) := by
  apply align id Function.injective_id
  intro i
  by_cases sm : (f i).n ≤ 1
  · exact TrioNext.reverse (tipIn _) (by rw [tipSize]; have := (f i).nonempty; omega)
  apply False.elim
  apply miss
  let i0 := Fin.castLE big 0
  let p := Equiv.swap i0 i
  apply align (p ∘ Fin.castLE big) (p.injective.comp (Fin.castLE_injective big))
  intro j
  cases j using Fin.cases with
  | zero =>
    change E (chain 1) (f (Equiv.swap i0 i i0))
    rw [Equiv.swap_apply_left]
    exact RayShape.edge (by omega)
  | succ _ => exact tipIn _

private theorem build (miss : ¬ E F T) : ∃ U, Code k T U := by
  generalize size : T.n = z
  induction z using Nat.strong_induction_on generalizing T with
  | h z ih =>
    obtain ⟨m,f,l,r,s⟩ := RayShape.split T
    have avoid : ¬ E F (node f) := fun e => miss (ProfileTrees.law.trans e r)
    by_cases big : k+2 ≤ m
    · exact ⟨_,.terminal big (ProfileTrees.law.trans l (terminalChildren big avoid))
        (ProfileTrees.law.trans (anyBush _ le_rfl) r)⟩
    by_cases zero : m=0
    · subst m
      exact ⟨_,.leaf (TrioNext.reverse (tipIn _) (by rw [s,total]; simp))⟩
    have all (i : Fin m) : ∃ U, Code k (f i) U := by
      apply ih (f i).n (by have := smaller f i; omega) _ rfl
      exact fun e => avoid (ProfileTrees.law.trans e (child f i))
    choose g good using all
    exact ⟨_,.branch (by omega) (by omega) l r good⟩

/-- A single map on middle inputs and on upper inputs avoiding the
elongated extension. Its reflection property covers comparisons from
a middle source to an upper target as well. -/
theorem compile (h : 1 ≤ k) : ∃ c : Tree 1 → Tree 1,
    (∀ T, ¬ E F T → (E B T ↔ E B (c T)) ∧ (c T).n ≤ (k+2)*T.n ∧
      ¬ E Z (c T) ∧ ¬ E (pair k) (c T) ∧ ¬ E (split k) (c T)) ∧
    ∀ T U, ¬ E F T → ¬ E F U → E (c T) (c U) → E T U := by
  classical
  have all (T : Tree 1) : ∃ U, ¬ E F T → Code k T U := by
    by_cases miss : ¬ E F T
    · obtain ⟨U,h⟩ := build miss
      exact ⟨U,fun _ => h⟩
    exact ⟨tip,fun a => (miss a).elim⟩
  choose c ok using all
  refine ⟨c,?_,fun T U a b => Code.reflect h (ok _ b) (ok _ a)⟩
  intro T a
  exact ⟨(ok _ a).upper,(ok _ a).fee,(ok _ a).markers⟩

#print axioms pairSize
#print axioms splitSize
#print axioms pairHigh
#print axioms splitHigh
#print axioms noPair
#print axioms noSplit
#print axioms noPairSplit
#print axioms compile
end TreeThree.SevenPath
end
