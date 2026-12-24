import TreeThree.MixedDelay

/-! Upper arms avoiding the unary extension of the larger star
become binary spines ending in that star. Each side is an original
child. A marked middle source can only enter one of these sides. -/
noncomputable section
namespace TreeThree.SevenSpine
open TreeResearch
open ProfileTrees (E)
open RayShape (node project align child bush up chain tipIn bushSize total)
open StarWarm (graft price high more)
open FullCode (full spine spineSize spineIn spineOrder)
open GuardPair (fork forkSize)
variable {k m n : Nat} {T U V W X Y : Tree 1}

local notation "A" => (bush (k+1))
local notation "B" => (bush (k+2))
local notation "Z" => (bush (k+3))
local notation "D" => (full (k+1) 2)
local notation "G" => (graft (k+1) (chain 1))

def mark (k : Nat) (T : Tree 1) := graft 2 (fork (full (k+1) 2) T)

theorem markContains (k T) : E (full (k+1) 2) (mark k T) :=
  ProfileTrees.law.trans (GuardPair.left _ _) (child (StarWarm.arms 2 _) 0)

theorem markInto (k T) : E T (mark k T) :=
  ProfileTrees.law.trans (GuardPair.right _ _) (child (StarWarm.arms 2 _) 0)

theorem markSize (k T) : (mark k T).n = T.n+(full (k+1) 2).n+4 := by
  rw [mark,price,forkSize]
  omega

theorem markCancel (e : E (mark k T) (mark k U)) : E T U :=
  GuardPair.cancel (StarWarm.reflect e)

theorem markAvoid (h : 2 ≤ k) (u : ¬ E B T) : ¬ E B (mark k T) := by
  apply StarWarm.avoid (by omega)
  intro e
  rcases project e with ⟨p,i,_⟩|⟨j,r⟩
  · exact (not_le_of_gt (by omega : 2 < k+2)) (NativeChildren.finiteInjection p (fun _ _ => @i _ _))
  rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) j with rfl|rfl
  · exact FullCode.fullDegree _ _ r
  exact u r

private theorem into {g : Fin m → Tree 1} (e : E (mark k T) (spine B g)) :
    E T (node g) := by
  induction m with
  | zero =>
    have l := ProfileTrees.mono e
    rw [spine,markSize,bushSize] at l
    have z : (A).n ≤ (D).n := ProfileTrees.mono
      (FullCode.fullIn (by omega : 0 < k+1) (by decide : 1 ≤ 2))
    rw [bushSize] at z
    omega
  | succ m ih =>
    rw [spine] at e
    rcases project e with ⟨p,i,_⟩|⟨j,r⟩
    · exact False.elim <| (not_le_of_gt (by decide : 2 < 3)) (NativeChildren.finiteInjection p (fun _ _ => @i _ _))
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) j with rfl|rfl
    · exact ProfileTrees.law.trans (markInto _ _) (ProfileTrees.law.trans r (child g 0))
    exact ProfileTrees.law.trans (ih (g:=fun i => g i.succ) r)
      (align Fin.succ (Fin.succ_injective _) (fun _ => ProfileTrees.law.refl _))

private theorem miss {g : Fin m → Tree 1} {f : Fin n → Tree 1} (big : 2 < n)
    (test : E B (node f)) (ban : ¬ E (node f) B) (small : ∀ i, ¬ E B (g i)) :
    ¬ E (node f) (spine B g) := by
  induction m with
  | zero => exact ban
  | succ m ih =>
    intro e
    rw [spine] at e
    rcases project e with ⟨p,i,_⟩|⟨j,r⟩
    · exact (not_le_of_gt big) (NativeChildren.finiteInjection p (fun _ _ => @i _ _))
    rcases (by decide : ∀ j : Fin 2, j=0 ∨ j=1) j with rfl|rfl
    · exact small 0 (ProfileTrees.law.trans test r)
    exact ih (g:=fun i => g i.succ) (fun i => small i.succ) r

private theorem size (g : Fin m → Tree 1) :
    (spine B g).n ≤ (k+3)*(node g).n := by
  rw [spineSize,bushSize,total,Nat.mul_add,Nat.mul_one,Finset.mul_sum]
  apply Nat.add_le_add (by omega)
  apply Finset.sum_le_sum
  intro i _
  have l := (g i).nonempty
  exact (by omega : (g i).n+1 ≤ 2*(g i).n).trans (Nat.mul_le_mul_right _ (by omega))

private inductive Code (k : Nat) : Tree 1 → Tree 1 → Prop where
  | build {m T} {f : Fin m → Tree 1} (l : E T (node f)) (r : E (node f) T)
      (low : ∀ i, ¬ E (bush (k+2)) (f i)) : Code k T (spine (bush (k+2)) f)

private theorem build (ban : ¬ E (up B) T) : ∃ U, Code k T U := by
  obtain ⟨m,f,l,r,_⟩ := RayShape.split T
  refine ⟨_,.build l r ?_⟩
  intro i e
  exact ban (ProfileTrees.law.trans (align (fun _ => i)
    (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => e)) r)

private theorem Code.reflect (a : Code k T U) (b : Code k X Y) (e : E U Y) :
    E T X := by
  cases a with
  | build l _ _ =>
    cases b with
    | build _ r low =>
      exact ProfileTrees.law.trans l (ProfileTrees.law.trans (spineOrder low e) r)

theorem compile (h : 2 ≤ k) : ∃ c : Tree 1 → Tree 1,
    (∀ T, ¬ E (up B) T → E B (c T) ∧ (c T).n ≤ (k+3)*T.n ∧
      ¬ E Z (c T) ∧ ¬ E G (c T) ∧ ∀ U, E (mark k U) (c T) → E U T) ∧
    ∀ T U, ¬ E (up B) T → ¬ E (up B) U → E (c T) (c U) → E T U := by
  classical
  have all (T : Tree 1) : ∃ U, ¬ E (up B) T → Code k T U := by
    by_cases ban : ¬ E (up B) T
    · obtain ⟨U,h⟩ := build ban
      exact ⟨U,fun _ => h⟩
    exact ⟨RayShape.tip,fun a => (ban a).elim⟩
  choose c ok using all
  refine ⟨c,?_,fun T U a b => Code.reflect (ok _ a) (ok _ b)⟩
  suffices aux : ∀ T U, Code k T U → E B U ∧ U.n ≤ (k+3)*T.n ∧
      ¬ E Z U ∧ ¬ E G U ∧ ∀ V, E (mark k V) U → E V T from
    fun T a => aux T _ (ok T a)
  intro T U a
  cases a with
  | @build m T f _ r low =>
    refine ⟨spineIn _ _,(size f).trans (Nat.mul_le_mul_left _ (ProfileTrees.mono r)),
      miss (by omega) (more (by omega)) ?_ low,miss (by omega) (high _ _) ?_ low,
      fun V e => ProfileTrees.law.trans (into e) r⟩
    · exact StarWarm.noSmall (T:=Z) (by rw [bushSize,bushSize]; omega)
    exact StarWarm.noSmall (T:=G) (by rw [price,bushSize,RayShape.chainSize]; omega)

#print axioms markContains
#print axioms markInto
#print axioms markSize
#print axioms markCancel
#print axioms markAvoid
#print axioms compile
end TreeThree.SevenSpine
end
