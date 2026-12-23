import TreeThree.DModel

/-! Give each arm a type and a payload. Higher types have more
markers but fewer long markers. A match forces equal types, and the
payload is too large to enter any marker. -/
namespace TreeThree.DSib
open NativeBranches FundingShapes EJ DModel
open EChain (tag amt)

theorem tagDive {k : Nat} {n : Nat} {xs : Fin n → Bi}
    (h : Enters (tag k) (graft C xs)) : ∃ i, Enters (tag k) (xs i) := by
  cases k <;> rw [tag] at h ⊢ <;>
    rcases (constructorLaw ..).mp h with ⟨bad,_⟩|sub <;> first | contradiction | exact sub

theorem noTagStem {k : Nat} {T : Bi} (h : ¬ Enters (tag k) T) (d : Nat) :
    ¬ Enters (tag k) (stem C d T) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    intro e
    rw [FundingShapes.stem] at e
    obtain ⟨_,sub⟩ := tagDive e
    exact ih sub

theorem noMore {T : Bi} {k l : Nat} (h : ¬ Enters (tag k) T) (le : k ≤ l) :
    ¬ Enters (tag l) T := fun e => h (into (EChain.tagMono le) e)

theorem noTag {T : Bi} (h : ¬ Has T) (k : Nat) : ¬ Enters (tag k) T :=
  noMore (k:=0) h (Nat.zero_le _)

theorem tagLt {k l : Nat} (lt : k < l) : ¬ Enters (tag l) (tag k) := by
  intro cmp
  have h := EChain.mono cmp
  rw [EChain.tagSize,EChain.tagSize] at h
  omega

theorem stemSize (d : Nat) (T : Bi) : amt (stem C d T) = amt T + d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [FundingShapes.stem,unary,amt,GoucherSize.sizeGraft]
    unfold amt at *
    simp [List.finRange,List.ofFn_succ,ih]
    omega

private theorem cancel {S T : Bi} {d : Nat}
    (cmp : Enters (stem C d S) (stem C d T)) : Enters S T := by
  induction d with
  | zero => exact cmp
  | succ d ih =>
    rw [FundingShapes.stem,FundingShapes.stem] at cmp
    rcases (constructorLaw ..).mp cmp with ⟨_,_,_,sub⟩|⟨_,dive⟩
    · exact ih (sub 0)
    exact ih (into (rootChild (a:=fun _ : Fin 1 => stem C d S) 0) dive)

def labels (k m a : Nat) (i : Fin (m+a)) :=
  if i.val < m-a then tag (k+1) else tag k

def kids (k m a : Nat) (T : Bi) :=
  EJ.join (labels k m a) (fun _ : Fin 1 => stem C (k+2) T)

def stamp (k m a : Nat) (T : Bi) := graft C (kids k m a T)

variable {k m a b : Nat} {S T : Bi}

theorem high (lo : a < m) (k : Nat) (T : Bi) : Enters (tag (k+1)) (stamp k m a T) := by
  let i : Fin (m+a) := ⟨0,by omega⟩
  have eq : kids k m a T (i.castAdd 1) = tag (k+1) := by
    rw [kids,join_left,labels,if_pos (by dsimp [i]; omega)]
  have hit := rootChild (a:=kids k m a T) (i.castAdd 1)
  rw [eq] at hit
  exact hit

theorem stampFree (k m a : Nat) (no : ¬ Enters (tag (k+1)) T) :
    ¬ Enters (tag (k+2)) (stamp k m a T) := by
  intro cmp
  obtain ⟨i,h⟩ := tagDive cmp
  cases i using Fin.addCases with
  | left i =>
    rw [kids,join_left,labels] at h
    split at h <;> exact tagLt (by omega) h
  | right i =>
    rw [kids,join_right] at h
    exact noTagStem (noMore no (by omega : k+1 ≤ k+2)) _ h

theorem stampLimited (small : k ≤ 1) (h : Limited T) : Limited (stamp k m a T) := by
  apply limitedNode
  intro i
  cases i using Fin.addCases with
  | left i =>
    rw [kids,join_left,labels]
    split <;> exact limitedTag (by omega)
  | right i => rw [kids,join_right]; exact limitedStem h _

private theorem highIndex (no : ¬ Enters (tag (k+1)) T) {i : Fin (m+a+1)}
    (cmp : Enters (tag (k+1)) (kids k m a T i)) : i.val < m-a := by
  cases i using Fin.addCases with
  | left i =>
    rw [kids,join_left,labels] at cmp
    split at cmp
    · exact ‹i.val < m-a›
    exact (tagLt (Nat.lt_succ_self k) cmp).elim
  | right i =>
    rw [kids,join_right] at cmp
    exact (noTagStem no _ cmp).elim

private theorem payloadIndex {X : Bi} (pk : k+2 < amt X) {i : Fin (m+a+1)}
    (cmp : Enters X (kids k m a T i)) : i = Fin.natAdd (m+a) (0 : Fin 1) := by
  cases i using Fin.addCases with
  | left i =>
    rw [kids,join_left,labels] at cmp
    have le := EChain.mono cmp
    unfold amt at pk
    split at le <;> rw [EChain.tagSize] at le <;> omega
  | right i => rw [Subsingleton.elim i (0 : Fin 1)]

theorem stampMatch (lo : a < m) (other : b < m) (no : ¬ Enters (tag (k+1)) T)
    (cmp : Enters (stamp k m a S) (stamp k m b T)) : a=b ∧ Enters S T := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,h⟩|⟨i,dive⟩
  · have bound := NativeChildren.finiteInjection f inj
    have long : m-a ≤ m-b := by
      let g := Fin.castLE (by omega : m-a ≤ m+a)
      have low (i : Fin (m-a)) : (f ((g i).castAdd 1)).val < m-b := by
        apply highIndex no
        have hit := h ((g i).castAdd 1)
        rw [kids,join_left,labels,if_pos (show (g i).val < m-a from i.isLt)] at hit
        exact hit
      refine NativeChildren.finiteInjection
        (fun i => ⟨(f ((g i).castAdd 1)).val,low i⟩) ?_
      intro i j e
      have same := inj ((g i).castAdd 1) ((g j).castAdd 1)
        (Fin.ext (congrArg (Fin.val (n:=m-b)) e))
      exact Fin.ext (congrArg (Fin.val (n:=m+a+1)) same)
    refine ⟨by omega,?_⟩
    have hit := h (Fin.natAdd (m+a) (0 : Fin 1))
    rw [kids,join_right] at hit
    have pos : 0 < amt S := List.length_pos_of_mem S.root
    have big : k+2 < amt (stem C (k+2) S) := by rw [stemSize]; omega
    rw [payloadIndex big hit,kids,join_right] at hit
    exact cancel hit
  cases i using Fin.addCases with
  | left i =>
    rw [kids.eq_1 k m b T,join_left,labels] at dive
    have prevent (j : Nat) : ¬ Enters (stamp k m a S) (tag j) := by
      cases j with
      | zero =>
        intro h
        obtain ⟨z,_⟩ := forcedDive _ _ _ _ (by omega : 0 < m+a+1) h
        exact z.elim0
      | succ j => exact EJPrelude.noMarker (by omega) _
    split at dive <;> exact (prevent _ dive).elim
  | right i =>
    rw [kids.eq_1 k m b T,join_right] at dive
    exact (noTagStem no _ (into (high lo k S) dive)).elim

theorem stampSize (k m a : Nat) (T : Bi) :
    amt (stamp k m a T) ≤ amt T + (m+a)*(k+2) + k+3 := by
  have bound (xs : List (Fin (m+a))) :
      (xs.map (fun i => amt (labels k m a i))).sum ≤ xs.length*(k+2) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have one : amt (labels k m a i) ≤ k+2 := by
        unfold amt labels
        split <;> rw [EChain.tagSize]
        omega
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have le := bound (List.finRange (m+a))
  rw [List.length_finRange] at le
  have hit := GoucherSize.sizeGraft C (kids k m a T)
  change amt (stamp k m a T) =
    1 + ((List.finRange (m+a+1)).map (fun i => amt (kids k m a T i))).sum at hit
  rw [hit,List.finRange_succ_last,List.map_append,List.map_map,List.sum_append]
  have last : kids k m a T (Fin.last (m+a)) = stem C (k+2) T := by
    rw [show Fin.last (m+a) = Fin.natAdd (m+a) (0 : Fin 1) from Fin.ext (by simp)]
    rw [kids,join_right]
  have first (i : Fin (m+a)) : kids k m a T i.castSucc = labels k m a i :=
    join_left (labels k m a) (fun _ : Fin 1 => stem C (k+2) T) i
  simp only [Function.comp_def,first,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    last,stemSize]
  omega

end TreeThree.DSib
