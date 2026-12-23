import TreeThree.GuardCore

/-! Distinct guard positions must map to distinct guard positions. If
the numbers agree, removing the guards preserves the matching on all
other arms. The argument uses no ordering of siblings. -/
namespace TreeThree.Guard
open NativeBranches FundingShapes GoucherShape GoucherReflect Band
open NativeComb (Mono)

variable {u v : Tag} {j k n m a b l : Nat} {S T : Bi} {X Y : Mono}

private theorem tagOrder (f : Fin u.k → Fin v.k) (inj : ∀ i j, f i = f j → i=j)
    (le : ∀ i : Fin u.k, u.height i ≤ v.height (f i)) : u.Leq v := by
  refine ⟨NativeChildren.finiteInjection f inj,?_⟩
  intro same i small a b src tgt
  by_contra lt
  let idx (j : Fin (u.k-i)) : Fin u.k := ⟨i+j.val,by omega⟩
  have high (j : Fin (u.k-i)) : i < (f (idx j)).val := by
    by_cases h : i < (f (idx j)).val
    · exact h
    have t := tgt _ (Nat.ge_of_not_lt h)
    have s := src _ (Nat.le_add_right i j.val) (idx j).isLt
    have q := le (idx j)
    change a ≤ u.height (idx j).val at s
    omega
  let g (j : Fin (u.k-i)) : Fin (v.k-(i+1)) := ⟨(f (idx j)).val-(i+1),by have := high j; omega⟩
  have gi (j k) (h : g j=g k) : j=k := by
    have e := congrArg Fin.val h
    change (f (idx j)).val-(i+1)=(f (idx k)).val-(i+1) at e
    have hj := high j
    have hk := high k
    have eq := inj (idx j) (idx k) (Fin.ext (by omega))
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  have := NativeChildren.finiteInjection g gi
  omega

/-- When all target guard positions are used, no old arm can use one. -/
private theorem remaining {n m k l : Nat} (f : Fin (n+k) → Fin (m+l))
    (fi : ∀ i j, f i=f j → i=j)
    (g : Fin k → Fin l) (gi : ∀ i j, g i=g j → i=j)
    (used : ∀ i, f (Fin.natAdd n i) = Fin.natAdd m (g i)) (same : k = l)
    (i : Fin n) : ∃ j : Fin m, f (i.castAdd k) = j.castAdd l := by
  cases eq : f (i.castAdd k) using Fin.addCases with
  | left j => exact ⟨j,rfl⟩
  | right z =>
    have none (j) : z ≠ g j := by
      intro e
      have h := fi _ _ (eq.trans ((congrArg (Fin.natAdd m) e).trans (used j).symm))
      have := congrArg Fin.val h
      simp at this
      omega
    let extend : Fin (k+1) → Fin l := Fin.cases z g
    have one : ∀ i j, extend i=extend j → i=j := by
      intro r s
      cases r using Fin.cases with
      | zero =>
        cases s using Fin.cases with
        | zero => exact fun _ => rfl
        | succ s => exact fun e => (none s e).elim
      | succ r =>
        cases s using Fin.cases with
        | zero => exact fun e => (none r e.symm).elim
        | succ s => exact fun e => congrArg Fin.succ (gi r s e)
    have := NativeChildren.finiteInjection extend one
    omega

theorem baseOrder (pos : 0 < 0+j) (cmp : Enters (base u j X) (base v k Y)) :
    u.Leq v ∧ (u.k=v.k → Enters (body 0 j X) (body 0 k Y)) := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,fi,hit⟩|⟨i,dive⟩
  · have forced (i : Fin u.k) :
        ∃ a : Fin v.k, f (Fin.natAdd (0+j+1) i) = Fin.natAdd (0+k+1) a ∧
          u.height i ≤ v.height a := by
      have h := hit (Fin.natAdd (0+j+1) i)
      rw [right] at h
      exact armOnly _ h
    let g (i : Fin u.k) := (forced i).choose
    have assigned (i) : f (Fin.natAdd (0+j+1) i) = Fin.natAdd (0+k+1) (g i) :=
      (forced i).choose_spec.1
    have gi (s t) (e : g s=g t) : s=t := by
      have h := fi _ _ ((assigned s).trans
        ((congrArg (Fin.natAdd (0+k+1)) e).trans (assigned t).symm))
      simpa using h
    refine ⟨tagOrder g gi (fun i => (forced i).choose_spec.2),?_⟩
    intro same
    have old := remaining f fi g gi assigned same
    let h (i) := (old i).choose
    apply (constructorLaw ..).mpr
    refine Or.inl ⟨rfl,h,?_,?_⟩
    · intro r s eq
      have e := fi _ _ ((old r).choose_spec.trans
        ((congrArg (Fin.castAdd v.k) eq).trans (old s).choose_spec.symm))
      simpa using e
    · intro i
      have sub := hit (i.castAdd _)
      rw [left,(old i).choose_spec,left] at sub
      exact sub
  · exact (lineNoSlot (.bottom pos) i (trans (baseIn u j X) dive)).elim

/-- Replace the terminal body only, retaining every band above it. -/
inductive Code (u : Tag) : Bi → Bi → Prop where
  | bottom {b : Nat} {X : Mono} (pos : 0 < 0+b) : Code u (body 0 b X) (base u b X)
  | step {S T : Bi} (a m : Nat) (sub : Code u S T) : Code u (band a m S) (band a m T)

theorem Code.source (h : Code u S T) : Line S := by
  induction h with
  | bottom pos => exact .bottom pos
  | step a m _ ih => exact .step a m ih

private theorem mapBand {S T U V : Bi} {a b n m : Nat}
    (f : Fin (a+m+1) → Fin (b+n+1)) (fi : ∀ i j, f i=f j → i=j)
    (hit : ∀ i, Enters (arms a m S i) (arms b n T (f i)))
    (last : (f (Fin.last (a+m))).val=b+n) (sub : Enters U V) :
    Enters (band a m U) (band b n V) := by
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,f,fi,?_⟩
  intro i
  by_cases eq : i=Fin.last (a+m)
  · subst i
    rw [lastArm,show f (Fin.last (a+m)) = Fin.last (b+n) from Fin.ext last,lastArm]
    exact sub
  have lt : i.val<a+m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => eq (Fin.ext h))
  have bnd : (f i).val<b+n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (f i).isLt)
    (fun h => eq (fi _ _ (Fin.ext (h.trans last.symm))))
  have e := hit i
  simp only [arms,if_pos lt,if_pos bnd] at e ⊢
  exact e

theorem Code.lift (h : Code u S T) : Enters S T := by
  induction h with
  | bottom => exact baseIn _ _ _
  | @step W _ a m _ ih => exact mapBand (S:=W) (T:=W) id (fun _ _ e => e) (fun _ => refl _) rfl ih

theorem Code.cost (h : Code u S T) : T.nodes.length ≤ S.nodes.length + u.fee := by
  induction h with
  | bottom => exact baseSize _ _ _
  | step _ _ _ ih => rw [Band.size,Band.size]; omega

theorem total (u : Tag) (h : Line S) : ∃ T, Code u S T := by
  induction h with
  | bottom pos => exact ⟨_,.bottom pos⟩
  | step a m _ ih =>
    obtain ⟨T,t⟩ := ih
    exact ⟨_,.step a m t⟩

theorem onlyLast {i : Fin (a+m+1)}
    (small : ¬Enters S long) (leaf : ¬Enters S (FundingShapes.leaf B))
    (hit : Enters S (arms a m T i)) : i.val = a+m ∧ Enters S T := by
  rw [arms] at hit
  split at hit
  · exact (small hit).elim
  split at hit
  · exact (leaf hit).elim
  exact ⟨by omega,hit⟩

theorem forceGreen {i : Fin (a+m+1)} {ks : Fin n → Bi} (pos : 0 < n)
    (h : Enters (graft C ks) (arms a m T i)) :
    i.val = a+m ∧ Enters (graft C ks) T :=
  onlyLast (noShort pos) (noLeaf pos) h

theorem noBottomPair (f : Fin (0+j+1+u.k) → Fin (a+m+1))
    (inj : ∀ i j, f i=f j → i=j)
    (hit : ∀ i, Enters (extend u (kids 0 j X) i) (arms a m T (f i))) : False := by
  have last (i : Fin u.k) : (f (Fin.natAdd (0+j+1) i)).val = a+m := by
    have sub := hit (Fin.natAdd (0+j+1) i)
    rw [right] at sub
    exact (forceGreen (by decide : 0 < 1) sub).1
  let z : Fin u.k := ⟨0,by have := u.two; omega⟩
  let o : Fin u.k := ⟨1,u.two⟩
  have eq := inj _ _ (Fin.ext ((last z).trans (last o).symm))
  have zo : z=o := by simpa using eq
  exact (by decide : 0 ≠ 1) (congrArg Fin.val zo)

theorem Code.compare {U V : Bi} (s : Code u S T) (t : Code v U V) (cmp : Enters T V) :
    u.Leq v ∧ (u.k=v.k → Enters S U) := by
  induction t generalizing S T with
  | @bottom k Y pos =>
    cases s with
    | bottom p => exact baseOrder p cmp
    | step a m hs =>
      rcases (constructorLaw ..).mp cmp with ⟨_,f,_,hit⟩|⟨i,dive⟩
      · have e := hit (Fin.last (a+m))
        rw [lastArm] at e
        exact (lineNoSlot hs.source _ (trans hs.lift e)).elim
      · exact (lineNoSlot hs.source i (trans hs.lift (drop dive))).elim
  | @step U V a m t ih =>
    have down (i) (dive : Enters T (arms a m V i)) :
        u.Leq v ∧ (u.k=v.k → Enters S (band a m U)) := by
      have sub := (onlyLast (fun h' => s.source.noLong (trans s.lift h'))
        (fun h' => s.source.noBlue (trans s.lift h')) dive).2
      have r := ih s sub
      refine ⟨r.1,fun eq => ?_⟩
      have e := r.2 eq
      obtain ⟨n,ks,h⟩ : ∃ n, ∃ ks : Fin n → Bi, S=graft C ks := by
        cases s <;> exact ⟨_,_,rfl⟩
      rw [h] at e ⊢
      apply (constructorLaw ..).mpr
      exact .inr ⟨Fin.last (a+m),by rw [lastArm]; exact e⟩
    cases s with
    | bottom =>
      rcases (constructorLaw ..).mp cmp with ⟨_,f,fi,hit⟩|⟨i,dive⟩
      · exact (noBottomPair f fi hit).elim
      · exact down i dive
    | step b n h =>
      rcases (constructorLaw ..).mp cmp with ⟨_,f,fi,hit⟩|⟨i,dive⟩
      · have last := hit (Fin.last (b+n))
        rw [lastArm] at last
        obtain ⟨fixed,sub⟩ := onlyLast (fun h' => h.source.noLong (trans h.lift h'))
          (fun h' => h.source.noBlue (trans h.lift h')) last
        have r := ih h sub
        exact ⟨r.1,fun eq => mapBand f fi hit fixed (r.2 eq)⟩
      · exact down i dive

#print axioms baseOrder
#print axioms Code.compare
end TreeThree.Guard
