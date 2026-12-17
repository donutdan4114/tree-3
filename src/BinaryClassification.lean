import BinarySpine
import NativeChildren
import CompilerCore

namespace BinaryClassification
open StandardTree NativeChildren CompilerCore BinarySpine

def IsBinary (p : TreePoint) := ∀ (x : V p.tree), Anc p.tree p.root x →
  (branches (⟨p.tree,x⟩ : TreePoint)).length≤2

theorem atRoot (p : TreePoint) (bin : IsBinary p) : (branches p).length≤2 :=
  bin p.root (refl _)

theorem binaryChild {p : TreePoint} (bin : IsBinary p) (i : Branch p) : IsBinary (pointAt p i) :=
  fun x h => bin x (trans i.property.1 h)

theorem indexInj (p : Point q) {i j : Branch p} (eq : (index p i).val=(index p j).val) : i=j :=
  (getIndex p i).symm.trans ((congrArg (branches p).get (Fin.ext eq)).trans (getIndex p j))

theorem universalUnique {p t : TreePoint} (bin : IsBinary p) (no : ¬Below p t)
    {j k : Branch t} (hj : Universal p t j) (hk : Universal p t k) : j=k := by
  classical
  apply Classical.byContradiction; intro ne
  let g (i : Branch p) := if (index p i).val=0 then j else k
  apply noUniversalAssignment no (Subsingleton.elim _ _) g (by
    intro i; dsimp [g]; split <;> assumption)
  intro i l eq
  apply indexInj p
  have bound := atRoot p bin
  have ib := (index p i).isLt; have lb := (index p l).isLt
  by_cases iz : (index p i).val=0 <;> by_cases lz : (index p l).val=0
  · omega
  · exact (ne (by simpa [g,iz,lz] using eq)).elim
  · exact (ne (by simpa [g,iz,lz] using eq.symm)).elim
  · omega

noncomputable def next (p : TreePoint) : Next := fun t => by
  classical exact if h : ∃ j, Universal p t j then some h.choose else none

theorem offSpine {p t : TreePoint} (bin : IsBinary p) (no : ¬Below p t)
    (i : Branch t) (side : next p t≠some i) : ∃ r : Branch p, ¬Below (pointAt p r) (pointAt t i) := by
  classical
  rcases classifiedOrUniversal p t i with u|missing
  · have yes : ∃ j, Universal p t j := ⟨i,u⟩
    have : yes.choose=i := universalUnique bin no yes.choose_spec u
    exact False.elim (side (by simp [next,yes,this]))
  · exact missing

theorem avoidChild {p t : TreePoint} (no : ¬Below p t) (i : Branch t) : ¬Below p (pointAt t i) :=
  fun e => no ((nativeMatchOrDive ..).mpr (Or.inr ⟨i,e⟩))

theorem spineAvoid (n : Next) (p t : TreePoint) (no : ¬Below p t) :
    ∀ s∈spine n t, ¬Below p s := by
  intro s h; rw [unfoldSpine] at h
  rcases List.mem_cons.mp h with rfl|mem
  · exact no
  · cases ht : n t with
    | none => simp [rest,ht] at mem
    | some j => exact spineAvoid n p (pointAt t j) (avoidChild no j) s (by simpa [rest,ht] using mem)
termination_by mass t
decreasing_by exact smaller ..

noncomputable def sides (p t : TreePoint) : List (Branch t) := by
  classical exact (branches t).filter (fun i => decide (next p t≠some i))

theorem memSides {p t : TreePoint} (i : Branch t) : i∈sides p t ↔ next p t≠some i := by
  classical simp [sides,inBranches]

theorem sidesNodup (p t : TreePoint) : (sides p t).Nodup := by
  classical exact (branchesNodup t).filter _

/-- Heterogeneous positions in two finite lists may carry duplicate values.
Subsequence comparison still yields an injection of their positions. -/
theorem subPositions {R : α → α → Prop} {xs ys : List α} (sub : NativeWQO.Sub R xs ys) :
    ∃ f : Fin xs.length → Fin ys.length, (∀ i j, f i=f j → i=j) ∧ ∀ i, R (xs.get i) (ys.get (f i)) := by
  induction sub with
  | nil => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | @skip xs ys y h ih =>
    obtain ⟨f,inj,good⟩ := ih
    exact ⟨fun i => (f i).succ,fun i j e => inj i j (Fin.succ_inj.mp e),good⟩
  | @take x y xs ys xy h ih =>
    obtain ⟨f,inj,good⟩ := ih
    let g : Fin (xs.length+1) → Fin (ys.length+1) := Fin.cases 0 (fun i => (f i).succ)
    refine ⟨g,?_,?_⟩
    · intro i j; refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun _ => rfl
      · exact fun eq => False.elim (Fin.succ_ne_zero _ eq.symm)
      · exact fun eq => False.elim (Fin.succ_ne_zero _ eq)
      · exact fun eq => congrArg Fin.succ (inj _ _ (Fin.succ_inj.mp eq))
    · intro i; refine Fin.cases xy (fun j => good j) i

theorem pullSub {α β : Type} {R : β → β → Prop} (f : α → β) {xs ys : List α}
    (h : NativeWQO.Sub R (xs.map f) (ys.map f)) :
    NativeWQO.Sub (fun x y => R (f x) (f y)) xs ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons x xs => cases h
  | cons y ys ih =>
    cases xs with
    | nil => exact NativeWQO.nilSub _
    | cons x xs =>
      cases h with
      | skip s => exact .skip (ih s)
      | take hit s => exact .take hit (ih s)

theorem strengthen {α : Type} {R S : α → α → Prop} {xs ys : List α} (sub : NativeWQO.Sub R xs ys)
    (change : ∀ x∈xs, ∀ y∈ys, R x y → S x y) : NativeWQO.Sub S xs ys := by
  induction sub with
  | nil => exact .nil
  | @skip xs ys y h ih => exact .skip (ih (fun x hx z hz => change x hx z (List.mem_cons_of_mem y hz)))
  | @take x y xs ys xy h ih =>
    exact .take (change x (by simp) y (by simp) xy) (ih (fun a ha b hb => change a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem y hb)))

#print axioms offSpine
end BinaryClassification
