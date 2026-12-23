import TreeThree.DSibStamp

/-! Inside one branch, follow the unique child containing a mark
until reaching its common parent. At that parent only, label each
child with its own type. The extra 01 pins that parent. -/
namespace TreeThree.DSib
open NativeBranches FundingShapes EJ DModel
open EChain (tag amt)

abbrev V := tag 1
abbrev U := tag 2
def long := unary C V
def clash := fork C V long

def Free (T : Bi) := ¬ Enters V T

inductive Item : Bi → Bi → Prop where
  | plain {T : Bi} (no : Free T) (lim : Limited T) : Item T (stamp 0 2 0 T)
  | marked {T : Bi} (clear : ¬ Has T) : Item (unary B T) (stamp 0 2 1 T)

def anchored {n : Nat} (ys : Fin n → Bi) :=
  EJ.join ys (fun _ : Fin 1 => V)

inductive Track : Bi → Bi → Prop where
  | bottom {n : Nat} {xs ys : Fin n → Bi} (pos : 0 < n)
      (items : ∀ i, Item (xs i) (ys i)) : Track (graft C xs) (graft C (anchored ys))
  | step {n : Nat} {xs ys : Fin n → Bi} (i : Fin n)
      (side : ∀ j, j ≠ i → xs j = ys j ∧ Free (ys j) ∧ Limited (ys j))
      (next : Track (xs i) (ys i)) : Track (graft C xs) (graft C ys)

theorem deeper {n : Nat} {xs : Fin n → Bi} {i : Fin n} {T : Bi} (e : Enters T (xs i)) :
    Enters (unary C T) (graft C xs) :=
  (constructorLaw ..).mpr (.inl
    ⟨rfl,fun _ => i,fun _ _ _ => Subsingleton.elim (α:=Fin 1) _ _,fun _ => e⟩)

theorem longHit {n : Nat} {xs : Fin n → Bi} (h : Enters V (graft C xs)) :
    Enters long (graft C xs) := by
  obtain ⟨i,e⟩ := tagDive h
  exact deeper e

theorem Item.contains {x y : Bi} (h : Item x y) : Enters long y := by
  cases h <;> exact longHit (high (by decide) 0 _)

theorem Item.noU {x y : Bi} (h : Item x y) : ¬ Enters U y := by
  cases h with
  | plain no _ => exact stampFree 0 2 0 no
  | marked clear => exact stampFree 0 2 1 (noTag clear _)

theorem Item.limited {x y : Bi} (h : Item x y) : Limited y := by
  cases h with
  | plain _ lim => exact stampLimited (by decide) lim
  | marked clear => exact stampLimited (by decide) (limitedGreen clear)

theorem Item.compare {x y t u : Bi} (a : Item x y) (b : Item t u)
    (cmp : Enters y u) : Enters x t := by
  cases a <;> cases b
  · exact (stampMatch (by decide) (by decide) (by assumption) cmp).2
  · rename_i clear
    exact (Nat.zero_ne_one (stampMatch (by decide) (by decide) (noTag clear _) cmp).1).elim
  · exact (Nat.one_ne_zero (stampMatch (by decide) (by decide) (by assumption) cmp).1).elim
  · rename_i clear
    have h := (stampMatch (by decide) (by decide) (noTag clear _) cmp).2
    exact (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ v => v,fun _ => h⟩)

theorem notV : ¬ Enters long V := by
  intro e
  have le := EChain.mono e
  exact (by decide : ¬ 3 ≤ 2) le

theorem lowNoClash {a : Nat} {T : Bi} (no : Free T) : ¬ Enters clash (stamp 0 2 a T) := by
  have low (i : Fin (2+a+1)) : ¬ Enters long (kids 0 2 a T i) := by
    cases i using Fin.addCases with
    | left j =>
      rw [kids,join_left,labels]
      split
      · exact notV
      exact fun e => notV (into e (EChain.tagMono (by decide : 0 ≤ 1)))
    | right j =>
      rw [kids,join_right]
      exact fun e => noTagStem no _ (into (rootChild (a:=fun _ : Fin 1 => V) 0) e)
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨_,f,_,h⟩|⟨i,dive⟩
  · exact low (f 1) (h 1)
  exact low i (into (rootChild
    (a:=fun j : Fin 2 => if j.val=0 then V else long) 1) dive)

theorem Item.misses {x y : Bi} (a : Item x y) : ¬ Enters clash y := by
  cases a with
  | plain no _ => exact lowNoClash no
  | marked clear => exact lowNoClash (noTag clear _)

theorem clashHere {n : Nat} {xs : Fin n → Bi} {i j : Fin n} (ne : i ≠ j)
    (a : Enters V (xs i)) (b : Enters long (xs j)) : Enters clash (graft C xs) := by
  let f (z : Fin 2) := if z.val=0 then i else j
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,f,?_,?_⟩
  · intro x y
    rcases EJPrelude.twoCases x with rfl|rfl <;> rcases EJPrelude.twoCases y with rfl|rfl <;>
      simp [f,ne,Ne.symm ne]
  intro x
  rcases EJPrelude.twoCases x with rfl|rfl
  · exact a
  exact b

theorem Track.clashHit {x y : Bi} (h : Track x y) : Enters clash y := by
  induction h with
  | @bottom n xs ys pos items =>
    let i : Fin n := ⟨0,pos⟩
    apply clashHere (i:=Fin.natAdd n (0 : Fin 1)) (j:=i.castAdd 1)
    · apply Fin.ne_of_val_ne
      simp [i]; omega
    · rw [anchored,join_right]
      exact EChain.self _
    rw [anchored,join_left]
    exact (items i).contains
  | step i _ _ ih => exact into ih (rootChild i)

theorem Track.contains {x y : Bi} (h : Track x y) : Enters V y :=
  into (rootChild (a:=fun j : Fin 2 => if j.val=0 then V else long) 0) h.clashHit

theorem Track.noU {x y : Bi} (h : Track x y) : ¬ Enters U y := by
  induction h with
  | bottom _ items =>
    intro e
    obtain ⟨i,dive⟩ := tagDive e
    cases i using Fin.addCases with
    | left j => rw [anchored,join_left] at dive; exact (items j).noU dive
    | right j => rw [anchored,join_right] at dive; exact tagLt (by decide) dive
  | step i side _ ih =>
    intro e
    obtain ⟨j,dive⟩ := tagDive e
    by_cases eq : j=i
    · subst j; exact ih dive
    exact noMore (side j eq).2.1 (by decide : 1 ≤ 2) dive

theorem Track.limited {x y : Bi} (h : Track x y) : Limited y := by
  induction h with
  | bottom _ items =>
    apply limitedNode
    intro i
    cases i using Fin.addCases with
    | left j => rw [anchored,join_left]; exact (items j).limited
    | right j => rw [anchored,join_right]; exact limitedTag (by decide)
  | step i side _ ih =>
    apply limitedNode
    intro j
    by_cases eq : j=i
    · subst j; exact ih
    exact (side j eq).2.2

end TreeThree.DSib
