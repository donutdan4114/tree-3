import TreeThree.FanGuardBase

/-! Reflection from the terminal frame up to the whole line. -/
namespace TreeThree.FanGuard
open NativeBranches FundingShapes Band
open Guard (Tag refl trans onlyLast forceGreen)

variable {w n m a : Nat} {u v : Tag} {S T : Bi} {ks : Fin n → Bi}

inductive Code (w : Nat) (u : Tag) : Bi → Bi → Prop where
  | bottom {n : Nat} {ks : Fin n → Bi} (ok : Holder w ks) : Code w u (graft C ks) (base w u ks)
  | step {S T : Bi} (a m : Nat) (sub : Code w u S T) : Code w u (band a m S) (band a m T)

theorem Code.source (h : Code w u S T) : Limit w S := by
  induction h with
  | bottom ok => exact .bottom ok
  | step a m _ ih => exact .step a m ih

theorem Code.target (h : Code w u S T) : Limit (w+1) T := by
  induction h with
  | bottom ok => exact .bottom (baseHolder ok _)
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

theorem Code.lift (h : Code w u S T) : Enters S T := by
  induction h with
  | bottom => exact baseIn _ _ _
  | @step W _ a m _ ih => exact mapBand (S:=W) (T:=W) id (fun _ _ e => e) (fun _ => refl _) rfl ih

theorem Code.cost (h : Code w u S T) : T.nodes.length ≤ S.nodes.length + fee w u := by
  induction h with
  | bottom => exact baseSize _ _ _
  | step _ _ _ ih => rw [Band.size,Band.size]; omega

theorem total (u : Tag) (h : Limit w S) : ∃ T, Code w u S T := by
  induction h with
  | bottom pos => exact ⟨_,.bottom pos⟩
  | step a m _ ih =>
    obtain ⟨T,t⟩ := ih
    exact ⟨_,.step a m t⟩

private theorem noBottomPair (f : Fin (n+u.k) → Fin (a+m+1))
    (inj : ∀ i j, f i=f j → i=j)
    (hit : ∀ i, Enters (extend w u ks i) (arms a m T (f i))) : False := by
  have last (i : Fin u.k) : (f (Fin.natAdd n i)).val = a+m := by
    have sub := hit (Fin.natAdd n i)
    obtain ⟨_,_,pos,eq⟩ := starts w (u.height i)
    rw [right,eq] at sub
    exact (forceGreen pos sub).1
  let z : Fin u.k := ⟨0,by have := u.two; omega⟩
  let o : Fin u.k := ⟨1,u.two⟩
  have eq := inj _ _ (Fin.ext ((last z).trans (last o).symm))
  have zo : z=o := by simpa using eq
  exact (by decide : 0 ≠ 1) (congrArg Fin.val zo)

theorem Code.compare {U V : Bi} (s : Code w u S T) (t : Code w v U V) (cmp : Enters T V) :
    u.Leq v ∧ (u.k=v.k → Enters S U) := by
  induction t generalizing S T with
  | @bottom k Y pos =>
    cases s with
    | bottom p => exact baseOrder p pos cmp
    | step a m hs =>
      rcases (constructorLaw ..).mp cmp with ⟨_,f,_,hit⟩|⟨i,dive⟩
      · have e := hit (Fin.last (a+m))
        rw [lastArm] at e
        exact (hs.target.noTip ((baseHolder pos v).2 _) e).elim
      · exact (hs.target.noTip ((baseHolder pos v).2 _) (drop dive)).elim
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

theorem Code.noNarrow {U : Bi} (s : Code w u S T) (h : Limit w U) : ¬ Enters T U := by
  induction s with
  | step _ _ _ ih => exact fun cmp => ih (drop cmp)
  | @bottom n ks ok =>
    induction h with
    | bottom base =>
      intro cmp
      rcases (constructorLaw ..).mp cmp with ⟨_,f,_,hit⟩|⟨i,dive⟩
      · let z : Fin u.k := ⟨0,by have := u.two; omega⟩
        have e := hit (Fin.natAdd n z)
        rw [right] at e
        exact (base.2 _).noWide _ e
      · exact (Limit.bottom (baseHolder ok u)).noTip (base.2 i) dive
    | step _ _ _ ih =>
      intro cmp
      rcases (constructorLaw ..).mp cmp with ⟨_,f,fi,hit⟩|⟨i,dive⟩
      · exact noBottomPair f fi hit
      · exact ih (forceGreen (by have := u.two; omega) dive).2

#print axioms Code.compare
#print axioms Code.noNarrow
end TreeThree.FanGuard
