import TreeThree.FanGuardLimit

/-! Adding the widest arms to an existing terminal frame. Every new arm
must map to another new arm. At equal multiplicity the old matching is
recovered by restricting to the remaining positions. -/
namespace TreeThree.FanGuard
open NativeBranches FundingShapes Band
open Guard (Tag refl trans)
variable {w n m k : Nat} {u v : Tag} {ks : Fin n → Bi} {ls : Fin m → Bi}

def fee (w : Nat) (u : Tag) := u.k*(u.cap+w+2)

def extend (w : Nat) (u : Tag) (ks : Fin n → Bi) (i : Fin (n+u.k)) :=
  if h : i.val < n then ks ⟨i.val,h⟩ else arm w (u.height (i.val-n))

def base (w : Nat) (u : Tag) (ks : Fin n → Bi) := graft C (extend w u ks)

@[simp] theorem left (w : Nat) (u : Tag) (ks : Fin n → Bi) (i : Fin n) :
    extend w u ks (i.castAdd u.k) = ks i := by simp [extend]

@[simp] theorem right (w : Nat) (u : Tag) (ks : Fin n → Bi) (i : Fin u.k) :
    extend w u ks (Fin.natAdd n i) = arm w (u.height i) := by simp [extend]

private theorem extendBound (u : Tag) (ks : Fin n → Bi) (r : Nat)
    (f : Fin (n+r) → Bi)
    (old : ∀ i : Fin n, f (i.castAdd r) = ks i)
    (extra : ∀ i, n ≤ i.val → (f i).nodes.length ≤ u.cap+w+2) :
    (graft C f).nodes.length ≤ (graft C ks).nodes.length + r*(u.cap+w+2) := by
  induction r with
  | zero =>
    have eq : f=ks := funext old
    rw [eq,Nat.zero_mul]; exact Nat.le_refl _
  | succ r ih =>
    let g (i : Fin (n+r)) := f i.castSucc
    have h := ih g (fun i => old i) (fun i le => extra _ le)
    have e := extra (Fin.last (n+r)) (by simp)
    rw [GoucherSize.sizeGraft] at h ⊢
    have range : List.finRange (n+(r+1)) = _ := @List.finRange_succ_last (n+r)
    rw [range,List.map_append,List.map_map,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.succ_mul]
    simp only [Function.comp_def,g] at h ⊢
    omega

theorem baseSize (w : Nat) (u : Tag) (ks : Fin n → Bi) :
    (base w u ks).nodes.length ≤ (graft C ks).nodes.length + fee w u := by
  apply extendBound (w:=w) u ks u.k (extend w u ks) (left _ _ _)
  intro i le
  rw [extend,dif_neg (by omega),size]
  exact Nat.add_le_add_right (Nat.add_le_add_right (u.bound _) _) _

theorem baseIn (w : Nat) (u : Tag) (ks : Fin n → Bi) :
    Enters (graft C ks) (base w u ks) := by
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,fun i => i.castAdd _,fun i j e => by have r := congrArg Fin.val e; exact Fin.ext r,?_⟩
  intro i
  rw [left]
  exact refl _

theorem baseHolder (ok : Holder w ks) (u : Tag) : Holder (w+1) (extend w u ks) := by
  obtain ⟨j,X,pos,e⟩ := ok.1
  refine ⟨⟨j,X,pos,trans e (baseIn _ _ _)⟩,?_⟩
  intro i
  cases i using Fin.addCases with
  | left i => rw [left]; exact (ok.2 i).raise
  | right i => rw [right]; exact .guarded w _ (by omega)

private theorem armOnly (ok : Holder w ks) (i : Fin (n+u.k))
    (cmp : Enters (arm w k) (extend w u ks i)) :
    ∃ a : Fin u.k, i = Fin.natAdd n a ∧ k ≤ u.height a := by
  cases i using Fin.addCases with
  | left i => rw [left] at cmp; exact ((ok.2 i).noWide _ cmp).elim
  | right i => rw [right] at cmp; exact ⟨i,rfl,height cmp⟩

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

theorem baseOrder (s : Holder w ks) (t : Holder w ls)
    (cmp : Enters (base w u ks) (base w v ls)) :
    u.Leq v ∧ (u.k=v.k → Enters (graft C ks) (graft C ls)) := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,fi,hit⟩|⟨i,dive⟩
  · have forced (i : Fin u.k) :
        ∃ a : Fin v.k, f (Fin.natAdd n i) = Fin.natAdd m a ∧
          u.height i ≤ v.height a := by
      have h := hit (Fin.natAdd n i)
      rw [right] at h
      exact armOnly t _ h
    let g (i : Fin u.k) := (forced i).choose
    have assigned (i) : f (Fin.natAdd n i) = Fin.natAdd m (g i) :=
      (forced i).choose_spec.1
    have gi (s t) (e : g s=g t) : s=t := by
      have h := fi _ _ ((assigned s).trans
        ((congrArg (Fin.natAdd m) e).trans (assigned t).symm))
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
  · exact ((Limit.bottom s).noTip ((baseHolder t v).2 i) (trans (baseIn _ _ _) dive)).elim

#print axioms baseOrder
end TreeThree.FanGuard
