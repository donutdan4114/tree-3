import TreeThree.ELOneShape

/-! Reflection for L₁. The green-only arm and the mixed arm have
incompatible markers. A match between mixed arms compares the stem
length and supplies a distinct target star for every source star. -/
namespace TreeThree.ELOne
open NativeBranches FundingShapes EJ
open EChain (star)
open Small (E)
open EFunded (Eligible)

def Match {n m : Nat} (as : Fin n → Nat) (bs : Fin m → Nat) :=
  ∃ f : Fin n → Fin m, (∀ i j, f i = f j → i=j) ∧ ∀ i, as i ≤ bs (f i)

theorem lineSize (k : Nat) : (line k).nodes.length = k+2 := EChain.stemSize _

private theorem lineIndex {k n : Nat} {ks : Fin n → Nat} {i : Fin (n+2)}
    (cmp : Enters (line k) (arms ks i)) : i.val < n := by
  cases i using Fin.addCases with
  | left i => exact i.isLt
  | right j =>
    rw [arms,join_right] at cmp
    have e := EChain.mono cmp
    rw [lineSize,extraArm] at e
    split at e <;> change _ + 2 ≤ 1 at e <;> omega

private theorem decode {n m : Nat} {as : Fin n → Nat} {bs : Fin m → Nat}
    (cmp : Enters (bundle as) (bundle bs)) : Match as bs := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,into⟩|⟨i,dive⟩
  · have hits (i : Fin n) : Enters (line (as i)) (arms bs (f (i.castAdd 2))) := by
      have h := into (i.castAdd 2)
      rw [arms,join_left] at h
      exact h
    let g (i : Fin n) : Fin m := ⟨_,lineIndex (hits i)⟩
    refine ⟨g,?_,?_⟩
    · intro i j h
      have eq : f (i.castAdd 2) = f (j.castAdd 2) := Fin.ext (congrArg (Fin.val (n:=m)) h)
      exact Fin.ext (congrArg (Fin.val (n:=n+2)) (inj _ _ eq))
    intro i
    have h := hits i
    rw [show f (i.castAdd 2) = (g i).castAdd 2 from Fin.ext rfl,arms,join_left] at h
    have le := EChain.mono h
    rw [lineSize,lineSize] at le
    omega
  exact (missesArms (hasBundle as) bs i dive).elim

private theorem fitStem {n m : Nat} {as : Fin n → Nat} {bs : Fin m → Nat} {a b : Nat}
    (cmp : Enters (stem C a (bundle as)) (stem C b (bundle bs))) :
    a ≤ b ∧ Match as bs := by
  induction b generalizing a with
  | zero =>
    rw [FundingShapes.stem] at cmp
    cases a with
    | zero => exact ⟨le_refl _,decode cmp⟩
    | succ a =>
      rw [FundingShapes.stem] at cmp
      have mark := hasStem (hasBundle as) a
      rcases (constructorLaw ..).mp cmp with ⟨_,f,_,h⟩|⟨i,dive⟩
      · have impossible : ¬ Enters (stem C a (bundle as)) (arms bs (f 0)) := by
          cases a with
          | zero => exact missesArms mark _ _
          | succ a => exact missesArms mark _ _
        exact (impossible (h 0)).elim
      exact (missesArms (hasStem (hasBundle as) (a+1)) bs i dive).elim
  | succ b ih =>
    rw [FundingShapes.stem] at cmp
    cases a with
    | zero =>
      obtain ⟨_,dive⟩ := forcedDive _ _ _ _ (by omega : 1 < n + 2) cmp
      exact ⟨Nat.zero_le _,(ih (a:=0) dive).2⟩
    | succ a =>
      rw [FundingShapes.stem] at cmp
      rcases (constructorLaw ..).mp cmp with ⟨_,_,_,h⟩|⟨_,dive⟩
      · obtain ⟨le,p⟩ := ih (a:=a) (h 0)
        exact ⟨Nat.succ_le_succ le,p⟩
      obtain ⟨le,p⟩ := ih (a:=a+1) dive
      exact ⟨Nat.le.step le,p⟩

private theorem noneClean {n : Nat} (p : 0 < n) (ks : Fin n → Nat)
    {T : Bi} (clear : ¬ Has T) (a : Nat) :
    ¬ Enters (stem C a (bundle ks)) (clean T) := by
  intro h
  have cmp := into (includeStem _ a) h
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,k⟩|⟨i,dive⟩
  · let j : Fin n := ⟨0,p⟩
    let i := j.castAdd 2
    let l := Fin.natAdd n (1 : Fin 2)
    have ij : i ≠ l := by apply Fin.ne_of_val_ne; simp [i,j,l]
    have hi : ¬(f i).val < 2 := by
      intro small
      have e := k i
      rw [cleanKids,if_pos small,show i = j.castAdd 2 from rfl,arms,join_left] at e
      exact notLeaf e
    have hl : ¬(f l).val < 2 := by
      intro small
      have e := k l
      rw [cleanKids,if_pos small,show l = Fin.natAdd n (1 : Fin 2) from rfl,arms,join_right] at e
      exact notLeaf e
    exact ij (inj i l (by omega))
  exact missesClean (hasBundle ks) clear i dive

private theorem cleanNone (T : Bi) {n : Nat} (ks : Fin n → Nat) (a : Nat) :
    ¬ Enters (clean T) (stem C a (bundle ks)) :=
  twoZeros (xs:=cleanKids T) (i:=0) (j:=1) (by decide) (EChain.self _) (EChain.self _) _ _

private theorem cleanMatch {X Y : Bi} (clear : ¬ Has Y) (cmp : Enters (clean X) (clean Y)) :
    Enters X Y := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,h⟩|⟨i,dive⟩
  · have low (i : Fin 3) (hi : i.val < 2) : (f i).val < 2 := by
      by_contra e
      have c := h i
      rw [cleanKids,if_pos hi,cleanKids,if_neg e] at c
      exact clear c
    have eq : f 2 = 2 := by
      have a := low 0 (by decide)
      have b := low 1 (by decide)
      have ab : f 0 ≠ f 1 := fun p => (by decide : (0 : Fin 3) ≠ 1) (inj _ _ p)
      have ac : f 0 ≠ f 2 := fun p => (by decide : (0 : Fin 3) ≠ 2) (inj _ _ p)
      have bc : f 1 ≠ f 2 := fun p => (by decide : (1 : Fin 3) ≠ 2) (inj _ _ p)
      omega
    have c := h 2
    rw [eq] at c
    exact c
  exact (missesClean (hasClean X) clear i dive).elim

private theorem toCluster {n : Nat} {k : Nat} {ks : Fin n → Nat}
    (h : Match (fun _ : Fin 1 => k) ks) (d : Nat) :
    Enters (star k) (stem C d (cluster ks)) := by
  obtain ⟨f,_,le⟩ := h
  exact into (EChain.starMono (le 0))
    (into (rootChild (a:=fun i => star (ks i)) (f 0)) (includeStem _ _))

private theorem clusters {n m : Nat} {as : Fin n → Nat} {bs : Fin m → Nat}
    (h : Match as bs) : Enters (cluster as) (cluster bs) := by
  obtain ⟨f,inj,le⟩ := h
  exact (constructorLaw ..).mpr (.inl ⟨rfl,f,inj,fun i => EChain.starMono (le i)⟩)

theorem recordMatch {s t : Record} (cmp : Enters s.code t.code) : Enters s.orig t.orig := by
  cases s with
  | plain X clear =>
    cases t with
    | plain Y ok => exact cleanMatch ok cmp
    | bare k => exact (cleanNone X (fun _ : Fin 1 => k) 0 cmp).elim
    | chain d p ks => exact (cleanNone X ks (d+1) cmp).elim
  | bare k =>
    cases t with
    | plain Y ok => exact (noneClean (by decide : 0 < 1) (fun _ => k) ok 0 cmp).elim
    | bare l =>
      obtain ⟨_,_,le⟩ := decode cmp
      exact EChain.starMono (le 0)
    | chain d p ks => exact toCluster (fitStem (a:=0) (b:=d+1) cmp).2 d
  | chain d p ks =>
    cases t with
    | plain Y ok => exact (noneClean p ks ok (d+1) cmp).elim
    | bare l => exact (Nat.not_succ_le_zero d (fitStem (a:=d+1) (b:=0) cmp).1).elim
    | chain e q ls =>
      obtain ⟨le,h⟩ := fitStem (a:=d+1) (b:=e+1) cmp
      exact liftStem (clusters h) (Nat.le_of_succ_le_succ le)

private theorem topIndex {n : Nat} {us : Fin n → Record} {d : Nat}
    {i : Fin (n+(4+d))} {r : Record} (cmp : Enters r.code (topKids us d i)) : i.val < n := by
  cases i using Fin.addCases with
  | left j => exact j.isLt
  | right j =>
    rw [topKids,join_right] at cmp
    exact (codeNotLeaf r cmp).elim

theorem topMatch {m n : Nat} {ts : Fin m → Record} {us : Fin n → Record} {d e : Nat}
    (cmp : Enters (graft C (topKids ts d)) (graft C (topKids us e))) :
    Enters (Plan.mixed ts).orig (Plan.mixed us).orig := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,h⟩|⟨i,dive⟩
  · have hits (i : Fin m) : Enters (ts i).code (topKids us e (f (i.castAdd (4+d)))) := by
      have a := h (i.castAdd (4+d))
      rw [topKids,join_left] at a
      exact a
    let g (i : Fin m) : Fin n := ⟨_,topIndex (hits i)⟩
    apply (constructorLaw ..).mpr
    refine .inl ⟨rfl,g,?_,?_⟩
    · intro i j eq
      have same := inj (i.castAdd (4+d)) (j.castAdd (4+d))
        (Fin.ext (congrArg (Fin.val (n:=n)) eq))
      exact Fin.ext (congrArg (Fin.val (n:=m+(4+d))) same)
    intro i
    have a := hits i
    rw [show f (i.castAdd (4+d)) = (g i).castAdd (4+e) from Fin.ext rfl,topKids,join_left] at a
    exact recordMatch a
  cases i using Fin.addCases with
  | left i =>
    rw [topKids,topKids,join_left] at dive
    exact (missesRecord ts d (us i) dive).elim
  | right i =>
    rw [topKids,topKids,join_right] at dive
    exact (notLeaf dive).elim

end TreeThree.ELOne
