import TreeThree.BinPattern
import TREEn

/-! Three families of nonbinary trees used to bound branching height. -/
namespace TreeThree.BinFamilies
open NativeComb NativeBranches CompilerMarkers BinPattern
open MarkerRank (stem stemSize intoStem)

def comb (a b c : Nat) := NativeComb.tree (ChartCore.spine a [b,c])

def crowned (a b c : Nat) :=
  stem a (push true (stem b (push true (stem c star))))

structure Family (f : Nat → Nat → Nat → Mono) : Prop where
  size (a b c : Nat) : (f a b c).nodes.length ≤ 10+a+b+c
  reflect {a b c x y z : Nat} : Enters (f a b c) (f x y z) → a≤x ∧ b≤y ∧ c≤z
  contains (a b c : Nat) : Enters star (f a b c)

theorem combSize (a b c : Nat) : (comb a b c).nodes.length = 5+a+b+c := by
  have h := CombLevels.cost ⟨a,[b,c]⟩
  change (comb a b c).nodes.length = _ at h
  rw [h]
  simp [CombLevels.weight, CombLevels.forks]
  omega

theorem combReflect {a b c x y z : Nat} (e : Enters (comb a b c) (comb x y z)) :
    a≤x ∧ b≤y ∧ c≤z := by
  have h := (CombLevels.coordOrder (s:=⟨a,[b,c]⟩) (t:=⟨x,[y,z]⟩) rfl).mp
    ((NativeBranches.exact ..).mp e)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem intoPush (s : Mono) : Enters s (push true s) :=
  enterChild s (arms true s) (zero true) (ident s)

/-- When the first fork cannot skip into the target's continuation,
both unary runs align up to length comparison. -/
private theorem align {s t : Mono} {a b : Nat}
    (block : ¬Enters (push true s) t)
    (e : Enters (stem a (push true s)) (stem b (push true t))) :
    a ≤ b ∧ Enters s t := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero =>
      rcases (step true true s t).mp e with ⟨_,sub⟩|dive
      · exact ⟨Nat.le_refl _,sub⟩
      · exact (block dive).elim
    | succ a =>
      have noChild (i : Fin (arity true)) : ¬Enters (push true s) (arms true t i) := by
        unfold arms
        split
        · exact block
        · exact notLeaf true s
      rcases (constructorLaw ..).mp e with ⟨_,f,_,children⟩|⟨j,dive⟩
      · exact (noChild (f 0) (compose (intoStem a _) (children 0))).elim
      · exact (noChild j (compose (intoStem (a+1) _) dive)).elim
  | succ b ih =>
    cases a with
    | zero =>
      obtain ⟨_,dive⟩ := forcedDive 0 0 (arms true s) (fun _ : Fin 1 => stem b (push true t))
        (by decide) e
      exact ⟨Nat.zero_le _, (ih (a:=0) dive).2⟩
    | succ a =>
      rcases (constructorLaw ..).mp e with ⟨_,_,_,children⟩|⟨_,dive⟩
      · obtain ⟨le,sub⟩ := ih (a:=a) (children 0)
        exact ⟨by omega,sub⟩
      · obtain ⟨le,sub⟩ := ih (a:=a+1) dive
        exact ⟨by omega,sub⟩

private theorem starSize : star.nodes.length = 4 := rfl

private theorem blocked (c z : Nat) : ¬Enters (push true (stem c star)) (stem z star) := by
  intro e
  have h := embSize (BinaryFunding.peel z (stem c star) leaf star e)
  rw [sizePair,stemSize] at h
  omega

private theorem blockedTwice (b c y z : Nat) :
    ¬Enters (push true (stem b (push true (stem c star)))) (stem y (push true (stem z star))) := by
  intro e
  let u := push true (stem c star)
  have h := BinaryFunding.peel y (stem b u) leaf (push true (stem z star)) e
  apply blocked c z
  rcases (step true true (stem b u) (stem z star)).mp h with ⟨_,sub⟩|dive
  · exact compose (intoStem b u) sub
  · exact compose (compose (intoStem b u) (intoPush _)) dive

theorem crownedFamily : Family crowned where
  size a b c := by
    simp only [crowned,stemSize,sizePush,arity,starSize]
    omega
  reflect {a b c x y z} e := by
    obtain ⟨le,sub⟩ := align (a:=a) (b:=x) (blockedTwice b c y z) e
    obtain ⟨le',last⟩ := align (a:=b) (b:=y) (blocked c z) sub
    have h := embSize last
    rw [stemSize,stemSize] at h
    exact ⟨le,le',by omega⟩
  contains a b c :=
    compose (compose (compose (compose (intoStem c star) (intoPush _))
      (intoStem b _)) (intoPush _)) (intoStem a _)

theorem tripleContains (s : Mono) : Enters star (triple s) := by
  apply (constructorLaw 0 0 (fun _ : Fin 3 => leaf) (arms3 s)).mpr
  exact Or.inl ⟨rfl,id,fun _ _ h => h,fun _ => leafAt _⟩

theorem tripleFamily : Family (fun a b c => triple (comb a b c)) where
  size a b c := by
    simp [triple, MarkerRank.sizeGraft, List.finRange, List.ofFn_succ, arms3, combSize,
      show leaf.nodes.length = 1 from rfl]
    omega
  reflect {a b c x y z} e := by
    apply combReflect
    rcases (constructorLaw ..).mp e with ⟨_,f,_,children⟩|⟨j,dive⟩
    · have h := children 0
      change Enters (comb a b c) (arms3 (comb x y z) (f 0)) at h
      unfold arms3 at h
      split at h
      · exact h
      · exact compose h (leafAt _)
    · have bad := compose (tripleContains (comb a b c)) dive
      unfold arms3 at bad
      split at bad
      · exact (OuterReserveObstruction.avoidsStar _ bad).elim
      · exact ((by decide : ¬4≤1) (embSize bad)).elim
  contains a b c := tripleContains _

theorem sideContains (s : Mono) : Enters star (side s) :=
  enterChild star (pairKids star s) 0 (ident _)

theorem sideFamily : Family (fun a b c => side (comb a b c)) where
  size a b c := by
    rw [side,sizePair,starSize,combSize]
    omega
  reflect {a b c x y z} e := by
    have no := OuterReserveObstruction.avoidsStar (ChartCore.spine x [y,z])
    rcases (pairLaw ..).mp e with ⟨_,sub⟩|⟨bad,_⟩|small|dive
    · exact combReflect sub
    · exact (no bad).elim
    · have h := embSize small
      rw [sizePair] at h
      omega
    · exact (no (compose (sideContains _) dive)).elim
  contains a b c := sideContains _

end TreeThree.BinFamilies

