import TreeThree.BinSaturation
import BinaryFunding

/-! The proof in BinFamilies generalizes to any fixed continuation. -/
namespace TreeThree.FanCut
open NativeComb NativeBranches CompilerMarkers
open BinSaturation (pattern)
open MarkerRank (stem stemSize intoStem)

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

variable {star : Mono}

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
  apply blocked (star:=star) c z
  rcases (step true true (stem b u) (stem z star)).mp h with ⟨_,sub⟩|dive
  · exact compose (intoStem b u) sub
  · exact compose (compose (intoStem b u) (intoPush _)) dive

theorem patternCost (a b c : Nat) (star : Mono) :
    (pattern a b c star).nodes.length = star.nodes.length+4+a+b+c := by
  simp only [pattern,stemSize,sizePush,arity]
  omega

theorem patternReflect {a b c x y z : Nat}
    (e : Enters (pattern a b c star) (pattern x y z star)) :
    a≤x ∧ b≤y ∧ c≤z := by
    obtain ⟨le,sub⟩ := align (a:=a) (b:=x) (blockedTwice (star:=star) b c y z) e
    obtain ⟨le',last⟩ := align (a:=b) (b:=y) (blocked c z) sub
    have h := embSize last
    rw [stemSize,stemSize] at h
    exact ⟨le,le',by omega⟩

theorem underPattern (a b c : Nat) (star : Mono) : Enters star (pattern a b c star) :=
    compose (compose (compose (compose (intoStem c star) (intoPush _))
      (intoStem b _)) (intoPush _)) (intoStem a _)

#print axioms patternCost
#print axioms patternReflect
#print axioms underPattern
end TreeThree.FanCut
