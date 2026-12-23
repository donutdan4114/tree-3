import TreeThree.EJShape

/-! The only way three distinct arms can contain zeros is a grouped
vertex with one old child. It has exactly three arms, and one of the
three ends immediately at a dummy zero. -/
namespace TreeThree.EJPrelude
open NativeBranches FundingShapes EJ
open Small (hit)
open Opening (after)
open OpeningHC (D)
open OpeningAD (first second)

private theorem avoidBlue {n : Nat} {a : Fin n → Bi} (pos : 0 < n)
    (ban : ∀ ks : List Nat, 0 < ks.length → ¬ Enters (graft B a) (pack ks))
    (x : Old) : ¬ Enters (graft B a) (build x) := by
  induction x with
  | @node m ks xs ih =>
    rw [node]
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    cases i using Fin.addCases with
    | left j => rw [arms_left] at dive; exact ih j dive
    | right j =>
      rw [arms_right,aux] at dive
      split_ifs at dive
      · exact ban ks (by assumption) dive
      all_goals
        obtain ⟨i,_⟩ := forcedDive _ _ _ _ pos dive
        exact i.elim0

theorem buildAfter {x : Old} (h : Has (source x)) : after hit D (real (build x)) := by
  apply (after_iff _).mpr
  refine ⟨?_,avoidBlue (by decide) (fun _ p => ((after_iff _).mp (packAfter p)).2.1) x,
    avoidBlue (by decide) (fun _ p => ((after_iff _).mp (packAfter p)).2.2) x⟩
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp ((hasBuild _).mpr h)
  exact ⟨f.f (0 : Fin 1),f.label (0 : Fin 1)⟩

variable {m : Nat} {ks : List Nat} {xs : Fin m → Old}

private theorem bounds (g : Good (source (.node ks xs))) (p : 0 < ks.length)
    {i : Fin (m+extra m ks)} (h : Has (arms ks xs i)) :
    i.val < m+2 ∧ (2 ≤ m → m ≤ i.val) := by
  cases i using Fin.addCases with
  | left j =>
    rw [arms_left] at h
    exact ⟨by simp; omega,fun ge => (unmarked g p ge j ((hasBuild _).mp h)).elim⟩
  | right j =>
    rw [arms_right] at h
    have := (auxHas h).2
    change m + j.val < m + 2 ∧ (2 ≤ m → m ≤ m + j.val)
    omega

private theorem force (g : Good (source (.node ks xs))) (wide : 3 ≤ m+extra m ks)
    {i j l : Fin (m+extra m ks)} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hi : Has (arms ks xs i)) (hj : Has (arms ks xs j)) (hl : Has (arms ks xs l)) :
    m+extra m ks = 3 ∧
    (arms ks xs i = leaf B ∨ arms ks xs j = leaf B ∨ arms ks xs l = leaf B) := by
  have p : 0 < ks.length := by
    by_contra e
    exact ij (singleArm g wide e hi hj)
  have a := bounds g p hi
  have b := bounds g p hj
  have c := bounds g p hl
  have one : m = 1 := by omega
  have total : m+extra m ks = 3 := by rw [extra,if_pos p,if_neg (by omega)]; omega
  let d := dummy m p
  have cover : i = d ∨ j = d ∨ l = d := by omega
  refine ⟨total,?_⟩
  rcases cover with rfl|rfl|rfl
  · exact .inl (dummy_arm xs p)
  · exact .inr (.inl (dummy_arm xs p))
  exact .inr (.inr (dummy_arm xs p))

private theorem noMany {n : Nat} {a : Fin n → Bi} (wide : 3 ≤ n)
    (avoid : ∀ ks, ¬ Enters (graft C a) (pack ks))
    (ban : ∀ {m : Nat} {ks : List Nat} {xs : Fin m → Old},
      Good (source (.node ks xs)) → ∀ f : Fin n → Fin (m+extra m ks),
      (∀ i j, f i = f j → i = j) → (∀ i, Enters (a i) (arms ks xs (f i))) → False)
    {x : Old} (g : Good (source x)) : ¬ Enters (graft C a) (build x) := by
  induction x with
  | @node m ks xs ih =>
    rw [node]
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨i,dive⟩
    · exact ban g f inj hit
    cases i using Fin.addCases with
    | left j =>
      rw [arms_left] at dive
      exact ih j (childGood g j) dive
    | right j =>
      rw [arms_right,aux] at dive
      split_ifs at dive
      · exact avoid ks dive
      all_goals
        obtain ⟨i,_⟩ := forcedDive _ _ _ _ (by omega : 0 < n) dive
        exact i.elim0

private theorem fourArms {f : Fin 4 → Fin (m+extra m ks)}
    (g : Good (source (.node ks xs))) (inj : ∀ i j, f i = f j → i = j)
    (a : Has (arms ks xs (f 0))) (b : Has (arms ks xs (f 1)))
    (c : Has (arms ks xs (f 2))) : False := by
  have le := NativeChildren.finiteInjection f inj
  have h := (force g (by omega) (fun eq => (by decide : (0 : Fin 4) ≠ 1) (inj _ _ eq))
    (fun eq => (by decide : (0 : Fin 4) ≠ 2) (inj _ _ eq))
    (fun eq => (by decide : (1 : Fin 4) ≠ 2) (inj _ _ eq)) a b c).1
  omega

private theorem threeArms {f : Fin 3 → Fin (m+extra m ks)}
    (g : Good (source (.node ks xs))) (inj : ∀ i j, f i = f j → i = j)
    (h : ∀ i, Enters (M 0) (arms ks xs (f i))) : False := by
  have has (i : Fin 3) : Has (arms ks xs (f i)) :=
    into (hasRoot (fun _ : Fin 1 => leaf C)) (h i)
  have bad (i : Fin 3) (e : arms ks xs (f i) = leaf B) : False := by
    have le := EChain.mono (h i)
    rw [markerSize,e] at le
    exact (by decide : ¬2 ≤ 1) le
  have forced := (force g (NativeChildren.finiteInjection f inj)
    (fun eq => (by decide : (0 : Fin 3) ≠ 1) (inj _ _ eq))
    (fun eq => (by decide : (0 : Fin 3) ≠ 2) (inj _ _ eq))
    (fun eq => (by decide : (1 : Fin 3) ≠ 2) (inj _ _ eq)) (has 0) (has 1) (has 2)).2
  exact forced.elim (bad 0) (fun e => e.elim (bad 1) (bad 2))

theorem buildSafe {x : Old} (g : Good (source x)) : Safe (build x) := by
  refine ⟨avoidBlue (by decide) (fun k _ => (packSafe k).1) x,?_,?_,?_⟩
  · apply noMany (by decide) (fun k => (packSafe k).2.1) _ g
    intro m ks xs good f inj h
    exact fourArms (f:=f) good inj (h 0) (h 1) (h 2)
  · apply noMany (by decide) (fun k => (packSafe k).2.2.1) _ g
    intro m ks xs good f inj h
    exact fourArms (f:=f) good inj (h 0) (h 1) (h 2)
  · apply noMany (by decide) (fun k => (packSafe k).2.2.2) _ g
    intro m ks xs good f inj h
    exact threeArms (f:=f) good inj h

#print axioms buildAfter
#print axioms buildSafe
end TreeThree.EJPrelude
