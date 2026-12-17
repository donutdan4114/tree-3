import TreeThree.GoucherShape
import NativeChildren

/-!
A long blue branch can only be assigned to another long blue branch.
Blue branches cannot enter the green payload. Equality of the two branch
counts therefore forces the payload to match the payload. A second green
root distinguishes the earlier stages from the later ones.
-/

namespace TreeThree.GoucherReflect
open NativeBranches FundingShapes TreeThree.GoucherShape
open NativeComb (Mono)

variable {a b c d : Nat} {X Y : Mono}

private theorem noLeaf {n : Nat} (h : 0 < n) {k : Fin n → Bi} {t u : Fin 2} :
    ¬ Enters (graft t k) (leaf u) := by
  intro e
  obtain ⟨i,_⟩ := forcedDive t u k (m:=0) Fin.elim0 h e
  exact i.elim0

private theorem noPure {T : Bi} (u : Address) (h : At T [] u) (blue : T.colour u = B) :
    ¬ Enters T (pureC Y) := by
  rintro ⟨e⟩
  have eq : C = B := (e.label h).trans blue
  contradiction

private theorem blueKid {i : Fin (a+b+1)} (h : i.val < a+b) :
    (kids a b X i).colour [] = B := by
  unfold kids
  split
  · rfl
  · rfl

theorem noBodyDive (ha : 0 < a+b) (i : Fin (c+d+1)) :
    ¬ Enters (body a b X) (kids c d Y i) := by
  unfold kids
  split
  · intro e
    obtain ⟨_,h⟩ := forcedDive C B (kids a b X) (fun _ : Fin 1 => leaf C) (by omega) e
    exact noLeaf (Nat.succ_pos _) h
  split
  · exact noLeaf (Nat.succ_pos _)
  · let j : Fin (a+b+1) := ⟨0,by omega⟩
    exact noPure ([j.val] ++ [])
      (by change At (graft C (kids a b X)) [j.val] []; exact (atArm C (kids a b X) j []).mpr (kids a b X j).root)
      ((labelArm C (kids a b X) j []).trans (blueKid ha))

/-- Restrict an embedding of a graft to one chosen source branch. -/
private theorem branch {n : Nat} {k : Fin n → Bi} {t : Fin 2} {T : Bi}
    (i : Fin n) (e : Enters (graft t k) T) : Enters (k i) T := by
  obtain ⟨f⟩ := e
  have arm {u : Address} (h : At (k i) [] u) : At (graft t k) [] (i.val::u) :=
    (atArm t k i u).mpr h
  refine ⟨⟨fun u => f.f (i.val::u), fun h => f.valid (arm h),
    fun hu hv eq => (List.cons.inj (f.injective (arm hu) (arm hv) eq)).2,
    fun hu => (f.label (arm hu)).trans (labelArm t k i _), ?_⟩⟩
  intro u v hu hv
  simpa only [same] using f.infimum (arm hu) (arm hv)

private theorem longOrder {i : Fin (a+b+1)} {j : Fin (c+d+1)}
    (hi : i.val < a) (e : Enters (kids a b X i) (kids c d Y j)) : j.val < c := by
  rw [kids, if_pos hi] at e
  by_cases h : j.val < c
  · exact h
  rw [kids, if_neg h] at e
  split at e
  · exact (noLeaf (by decide : 0 < 1) e).elim
  · exact (noPure [] (show At long [] [] from long.root) rfl e).elim

private theorem blueOrder {i : Fin (a+b+1)} {j : Fin (c+d+1)}
    (hi : i.val < a+b) (e : Enters (kids a b X i) (kids c d Y j)) : j.val < c+d := by
  by_cases h : j.val < c+d
  · exact h
  rw [show kids c d Y j = pureC Y by simp [kids,h,show ¬j.val < c by omega]] at e
  exact (noPure [] (show At (kids a b X i) [] [] from (kids a b X i).root)
    (blueKid hi) e).elim

private theorem prefixBound {m n p q : Nat} (f : Fin m → Fin n)
    (inj : ∀ i j, f i = f j → i = j) (size : p ≤ m)
    (bound : ∀ i, i.val < p → (f i).val < q) : p ≤ q := by
  let index (i : Fin p) : Fin m := ⟨i.val, Nat.lt_of_lt_of_le i.isLt size⟩
  let g (i : Fin p) : Fin q := ⟨(f (index i)).val, bound (index i) i.isLt⟩
  apply NativeChildren.finiteInjection g
  intro i j eq
  have valEq := congrArg Fin.val eq
  have same := inj (index i) (index j) (Fin.ext valEq)
  have back := congrArg Fin.val same
  exact Fin.ext back

theorem bodyOrder (ha : 0 < a+b) (e : Enters (body a b X) (body c d Y)) :
    a ≤ c ∧ a+b ≤ c+d ∧ (a=c → b=d → Enters X Y) := by
  rcases (constructorLaw C C (kids a b X) (kids c d Y)).mp e with
    ⟨_,f,inj,hit⟩ | ⟨i,h⟩
  · have blues : ∀ i, i.val < a+b → (f i).val < c+d :=
      fun i hi => blueOrder hi (hit i)
    refine ⟨prefixBound f inj (by omega) (fun i hi => longOrder hi (hit i)),
      prefixBound f inj (by omega) blues, ?_⟩
    intro eq₁ eq₂
    let last : Fin (a+b+1) := ⟨a+b,by omega⟩
    have fixed : (f last).val = c+d := by
      apply Classical.byContradiction
      intro bad
      have all : ∀ i, i.val < a+b+1 → (f i).val < c+d := by
        intro i _
        by_cases h : i.val < a+b
        · exact blues i h
        have : i = last := Fin.ext (show i.val = a+b by omega)
        rw [this]
        have := (f last).isLt
        omega
      have := prefixBound f inj (Nat.le_refl _) all
      omega
    have sub := hit last
    rw [kids, if_neg (show ¬last.val < a by dsimp [last]; omega),
      if_neg (show ¬last.val < a+b by dsimp [last]; omega), kids, fixed,
      if_neg (by omega : ¬c+d < c), if_neg (by omega : ¬c+d < c+d)] at sub
    exact (FundingTail.pureOrder _ _).mp sub
  · exact (noBodyDive ha i h).elim

theorem separated (ha : 0 < a+b) : ¬ Enters (crown a b X) (body c d Y) := by
  intro e
  rcases (constructorLaw C C (fun _ : Fin 1 => body a b X) (kids c d Y)).mp e with
    ⟨_,f,_,hit⟩ | ⟨i,h⟩
  · exact noBodyDive ha (f 0) (hit 0)
  · exact noBodyDive ha i (branch (k:=fun _ : Fin 1 => body a b X) (t:=C) 0 h)

theorem crownOrder (ha : 0 < a+b) (e : Enters (crown a b X) (crown c d Y)) :
    a ≤ c ∧ a+b ≤ c+d ∧ (a=c → b=d → Enters X Y) := by
  rcases (constructorLaw C C (fun _ : Fin 1 => body a b X)
    (fun _ : Fin 1 => body c d Y)).mp e with ⟨_,_,_,hit⟩ | ⟨_,h⟩
  · exact bodyOrder ha (hit 0)
  · exact (separated ha h).elim

end TreeThree.GoucherReflect
