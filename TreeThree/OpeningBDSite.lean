import TreeThree.OpeningMark

/-! A one-vertex extension of a finite meet tree. A site specifies an
upper set and its attachment point. The new vertex sits just above that
upper set. The empty and total sets add a leaf and a root, respectively.
A set of whole child branches gives a new vertex grouping those branches. -/
namespace TreeThree.OpeningBD
open TreeResearch Small
open StandardTree (Anc refl anti trans along glb left right)
open NativeAddresses (root above)

structure Site (T : Bi) where
  base : V T
  under : V T → Prop
  closed : ∀ {x y}, Anc T x y → under x → under y
  baseLow : ∀ {x}, under x → Anc T base x
  attach : ∀ {x y}, Anc T x y → ¬under x → under y → Anc T x base

namespace Site
variable {T : Bi} (P : Site T)
abbrev New (T : Bi) := Fin (T.n+1)

def leaf (T : Bi) (z : V T) : Site T where
  base := z
  under _ := False
  closed _ h := h
  baseLow h := h.elim
  attach _ _ h := h.elim

noncomputable def parent (T : Bi) : Site T where
  base := root T
  under _ := True
  closed _ h := h
  baseLow _ := above ..
  attach _ no _ := (no trivial).elim

def le (x y : New T) : Prop :=
  Fin.cases (Fin.cases True (fun j => P.under j) y)
    (fun i => Fin.cases (¬ P.under i ∧ Anc T i P.base) (fun j => Anc T i j) y) x

@[simp] theorem le00 : P.le 0 0 := by simp [le]
@[simp] theorem le0s (j : V T) : P.le 0 j.succ ↔ P.under j := by simp [le]
@[simp] theorem les0 (i : V T) : P.le i.succ 0 ↔ ¬ P.under i ∧ Anc T i P.base := by simp [le]
@[simp] theorem less (i j : V T) : P.le i.succ j.succ ↔ Anc T i j := by simp [le]

theorem reflex (x : New T) : P.le x x := by
  cases x using Fin.cases with
  | zero => exact P.le00
  | succ i => exact (P.less i i).mpr (refl _)

theorem antisymm {x y : New T} (xy : P.le x y) (yx : P.le y x) : x=y := by
  cases x using Fin.cases <;> cases y using Fin.cases <;> simp at xy yx ⊢
  · exact (yx.1 xy).elim
  · exact (xy.1 yx).elim
  · exact anti xy yx

theorem chain {x y z : New T} (xy : P.le x y) (yz : P.le y z) : P.le x z := by
  cases x using Fin.cases <;> cases y using Fin.cases <;> cases z using Fin.cases <;>
    simp at xy yz ⊢
  · exact yz
  · exact P.closed yz xy
  · exact xy
  · exact trans xy.2 (P.baseLow yz)
  · exact ⟨fun h => yz.1 (P.closed xy h),trans xy yz.2⟩
  · exact trans xy yz

theorem linear {x y z : New T} (xz : P.le x z) (yz : P.le y z) :
    P.le x y ∨ P.le y x := by
  cases x using Fin.cases <;> cases y using Fin.cases <;> cases z using Fin.cases <;>
    simp at xz yz ⊢
  · exact Or.inr yz
  · rename_i i j
    by_cases h : P.under i
    · exact Or.inl h
    · exact Or.inr ⟨h,P.attach yz h xz⟩
  · exact Or.inl xz
  · rename_i i j
    by_cases h : P.under i
    · exact Or.inr h
    · exact Or.inl ⟨h,P.attach xz h yz⟩
  · exact along xz.2 yz.2
  · exact along xz yz

noncomputable def crossing (x : V T) : New T := by
  classical
  exact if P.under x then 0 else (T.meet x P.base).succ

noncomputable def combine (x y : V T) : New T := by
  classical
  exact if P.under x ∧ P.under y ∧ ¬ P.under (T.meet x y) then 0 else (T.meet x y).succ

noncomputable def inf (x y : New T) : New T :=
  Fin.cases (Fin.cases 0 (fun j => P.crossing j) y)
    (fun i => Fin.cases (P.crossing i) (fun j => P.combine i j) y) x

@[simp] theorem inf00 : P.inf 0 0 = 0 := by simp [inf]
@[simp] theorem inf0s (j : V T) : P.inf 0 j.succ = P.crossing j := by simp [inf]
@[simp] theorem infs0 (i : V T) : P.inf i.succ 0 = P.crossing i := by simp [inf]
@[simp] theorem infss (i j : V T) : P.inf i.succ j.succ = P.combine i j := by simp [inf]

theorem comm (x y : New T) : P.inf x y = P.inf y x := by
  cases x using Fin.cases <;> cases y using Fin.cases <;> simp
  rename_i i j
  unfold combine
  rw [T.comm i j]
  split <;> split <;> first | rfl | tauto

theorem lower (x y : New T) : P.le (P.inf x y) x := by
  cases x using Fin.cases <;> cases y using Fin.cases <;> simp
  · unfold crossing
    split
    · exact P.le00
    · rename_i h
      exact (P.les0 _).mpr ⟨fun a => h (P.closed (left ..) a),right ..⟩
  · unfold crossing
    split
    · exact (P.le0s _).mpr (by assumption)
    · exact (P.less _ _).mpr (left ..)
  · unfold combine
    split
    · rename_i h
      exact (P.le0s _).mpr h.1
    · exact (P.less _ _).mpr (left ..)

private theorem cross_bound {x : New T} {i : V T} (h : P.le x 0)
    (k : P.le x i.succ) : P.le x (P.crossing i) := by
  unfold crossing
  split
  · exact h
  · rename_i no
    cases x using Fin.cases <;> simp at h k ⊢
    · exact (no k).elim
    exact glb k h.2

theorem greatest {x y z : New T} (xy : P.le x y) (xz : P.le x z) : P.le x (P.inf y z) := by
  cases y using Fin.cases <;> cases z using Fin.cases <;> simp
  · exact xy
  · exact P.cross_bound xy xz
  · exact P.cross_bound xz xy
  · rename_i i j
    unfold combine
    split
    · rename_i h
      cases x using Fin.cases <;> simp at xy xz ⊢
      have outside : ¬ P.under _ := fun a => h.2.2 (P.closed (glb xy xz) a)
      exact ⟨outside,P.attach xy outside h.1⟩
    · rename_i no
      cases x using Fin.cases <;> simp at xy xz ⊢
      · exact Classical.byContradiction (fun h => no ⟨xy,xz,h⟩)
      exact glb xy xz

theorem lower' (x y : New T) : P.le (P.inf x y) y := by rw [P.comm]; exact P.lower ..

theorem le_iff {x y : New T} : P.le x y ↔ P.inf x y = x := by
  exact ⟨fun h => P.antisymm (P.lower ..) (P.greatest (P.reflex _) h),
    fun h => h ▸ P.lower' x y⟩

theorem assoc (x y z : New T) : P.inf (P.inf x y) z = P.inf x (P.inf y z) := by
  apply P.antisymm
  · exact P.greatest (P.chain (P.lower ..) (P.lower ..))
      (P.greatest (P.chain (P.lower ..) (P.lower' ..)) (P.lower' ..))
  · exact P.greatest (P.greatest (P.lower ..) (P.chain (P.lower' ..) (P.lower ..)))
      (P.chain (P.lower' ..) (P.lower' ..))

noncomputable def insert (c : Bit) (f : V T → Bit) : Bi where
  n := T.n+1
  nonempty := Nat.succ_pos _
  colour := Fin.cases c f
  meet := P.inf
  idem x := P.le_iff.mp (P.reflex x)
  comm := P.comm
  assoc := P.assoc
  ancestorsLinear _ _ _ a b :=
    (P.linear (P.le_iff.mpr a) (P.le_iff.mpr b)).imp P.le_iff.mp P.le_iff.mp

@[simp] theorem c0 (c : Bit) (f : V T → Bit) : (P.insert c f).colour (0 : New T) = c := by
  simp [insert]

@[simp] theorem cs (c : Bit) (f : V T → Bit) (i : V T) :
    (P.insert c f).colour i.succ = f i := by simp [insert]

@[simp] theorem order (c : Bit) (f : V T → Bit) (i j : New T) :
    Anc (P.insert c f) i j ↔ P.le i j := P.le_iff.symm

@[simp] theorem oldOrder (c : Bit) (f : V T → Bit) (i j : V T) :
    Anc (P.insert c f) i.succ j.succ ↔ Anc T i j := by rw [P.order,P.less]

@[simp] theorem leafMeet (c : Bit) (f : V T → Bit) (i j z : V T) :
    ((leaf T z).insert c f).meet i.succ j.succ = (T.meet i j).succ := by
  change (leaf T z).inf i.succ j.succ = (T.meet i j).succ
  rw [infss]
  simp [combine,leaf]

@[simp] theorem parentMeet (c : Bit) (f : V T → Bit) (i j : V T) :
    ((parent T).insert c f).meet i.succ j.succ = (T.meet i j).succ := by
  change (parent T).inf i.succ j.succ = (T.meet i j).succ
  rw [infss]
  simp [combine,parent]

@[simp] theorem leafLow (z i : V T) : (leaf T z).le i.succ 0 ↔ Anc T i z := by
  rw [les0]; simp [leaf]

@[simp] theorem leafHigh (z i : V T) : ¬(leaf T z).le 0 i.succ := by
  rw [le0s]; simp [leaf]

@[simp] theorem parentLow (i : V T) : ¬(parent T).le i.succ 0 := by
  rw [les0]; simp [parent]

@[simp] theorem parentHigh (i : V T) : (parent T).le 0 i.succ :=
  (le0s _ _).mpr trivial

end Site

theorem mapAnc {S T : Bi} (e : Embedding S T) {x y : V S} (a : Anc S x y) :
    Anc T (e.f x) (e.f y) := (e.infimum x y).symm.trans (congrArg e.f a)

theorem mapAbove {S T : Bi} (e : Embedding S T) {x y : V S} (a : Above S x y) :
    Above T (e.f x) (e.f y) := ⟨mapAnc e a.1,fun g => a.2 (e.inj g)⟩

#print axioms Site.insert
end TreeThree.OpeningBD
