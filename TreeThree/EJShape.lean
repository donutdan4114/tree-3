import TreeThree.EJLocal
import TreeThree.EJPreludePack

/-! Bundle every nonempty set of direct zero components into a list
with a separate zero leaf. The bundle and leaf force two zero arms.
When there is no old child the two additional leaves force degree four.
Protect each unary old node with a leaf and each old leaf with three. -/
namespace TreeThree.EJ
open NativeBranches FundingShapes EJPrelude

def extra (m : Nat) (ks : List Nat) :=
  if 0 < ks.length then (if m=0 then 4 else 2) else
    if m=0 then 3 else if m=1 then 1 else 0

def aux (m : Nat) (ks : List Nat) (j : Fin (extra m ks)) : Bi :=
  if 0 < ks.length then (if j.val=0 then pack ks else if j.val=1 then leaf B else leaf C)
  else leaf C

def build : Old → Bi
  | @Old.node m ks xs => graft C (join (fun i => build (xs i)) (aux m ks))

def arms {m : Nat} (ks : List Nat) (xs : Fin m → Old) :=
  join (fun i => build (xs i)) (aux m ks)

theorem node {m : Nat} (ks : List Nat) (xs : Fin m → Old) :
    build (.node ks xs) = graft C (arms ks xs) := by rw [build]; rfl

variable {m : Nat} {ks : List Nat} {xs : Fin m → Old}

@[simp] theorem arms_left (ks : List Nat) (xs : Fin m → Old) (i : Fin m) :
    arms ks xs (i.castAdd _) = build (xs i) := join_left _ _ _

@[simp] theorem arms_right (ks : List Nat) (xs : Fin m → Old) (i : Fin (extra m ks)) :
    arms ks xs (Fin.natAdd m i) = aux m ks i := join_right _ _ _

theorem arity (m : Nat) (ks : List Nat) : 2 ≤ m+extra m ks := by
  unfold extra
  split_ifs <;> omega

theorem pair (m : Nat) (pos : 0 < ks.length) : 2 ≤ extra m ks := by
  rw [extra,if_pos pos]
  split <;> omega

theorem grouped (m : Nat) (pos : 0 < ks.length) : 3 ≤ m+extra m ks := by
  rw [extra,if_pos pos]
  split <;> omega

def slot (m : Nat) (pos : 0 < ks.length) : Fin (m+extra m ks) :=
  Fin.natAdd m ⟨0,Nat.lt_of_lt_of_le (by decide) (pair m pos)⟩

def dummy (m : Nat) (pos : 0 < ks.length) : Fin (m+extra m ks) :=
  Fin.natAdd m ⟨1,pair m pos⟩

theorem different (pos : 0 < ks.length) : slot m pos ≠ dummy m pos := by
  apply Fin.ne_of_val_ne
  simp [slot,dummy]

theorem slot_arm (xs : Fin m → Old) (pos : 0 < ks.length) :
    arms ks xs (slot m pos) = pack ks := by rw [slot,arms_right]; simp [aux,pos]

theorem dummy_arm (xs : Fin m → Old) (pos : 0 < ks.length) :
    arms ks xs (dummy m pos) = leaf B := by rw [dummy,arms_right]; simp [aux,pos]

theorem hasPack (pos : 0 < ks.length) : Has (pack ks) :=
  into (hasRoot (fun _ : Fin 1 => leaf C)) (tagged pos)

theorem auxHas {i : Fin (extra m ks)} (h : Has (aux m ks i)) :
    0 < ks.length ∧ i.val < 2 := by
  unfold aux at h
  split_ifs at h <;> first | exact (noGreen h).elim | constructor <;> omega

theorem hasBuild (x : Old) : Has (build x) ↔ Has (source x) := by
  induction x with
  | @node m ks xs ih =>
    rw [node,hasNode,hasSource]
    constructor
    · rintro ⟨i,h⟩
      cases i using Fin.addCases with
      | left i => rw [arms_left] at h; exact .inr ⟨i,(ih i).mp h⟩
      | right j => rw [arms_right] at h; exact .inl (auxHas h).1
    rintro (p|⟨i,h⟩)
    · exact ⟨slot m p,by rw [slot_arm]; exact hasPack p⟩
    exact ⟨i.castAdd _,by rw [arms_left]; exact (ih i).mpr h⟩

theorem singleArm (g : Good (source (.node ks xs))) (hn : 3 ≤ m+extra m ks)
    (empty : ¬ 0 < ks.length) {i j : Fin (m+extra m ks)}
    (hi : Has (arms ks xs i)) (hj : Has (arms ks xs j)) : i=j := by
  cases i using Fin.addCases with
  | right i => rw [arms_right] at hi; exact (empty (auxHas hi).1).elim
  | left i =>
    cases j using Fin.addCases with
    | right j => rw [arms_right] at hj; exact (empty (auxHas hj).1).elim
    | left j =>
      rw [arms_left] at hi hj
      have hm : 3 ≤ m := by
        have := i.isLt
        rw [extra,if_neg empty] at hn
        split_ifs at hn <;> omega
      exact congrArg _ (single g hm i j ((hasBuild _).mp hi) ((hasBuild _).mp hj))

theorem tall (x : Old) :
    ∃ k, ∃ a : Fin k → Bi, 2 < k ∧ Enters (graft C a) (build x) := by
  induction x with
  | @node m ks xs ih =>
    rw [node]
    by_cases p : 0 < m
    · let i : Fin m := ⟨0,p⟩
      obtain ⟨k,a,hk,cmp⟩ := ih i
      refine ⟨k,a,hk,(constructorLaw ..).mpr (.inr ⟨i.castAdd _,?_⟩)⟩
      rw [arms_left]
      exact cmp
    exact ⟨_,_,by unfold extra; split_ifs <;> omega,EChain.self _⟩

theorem notAux (x : Old) (i : Fin (extra m ks)) : ¬ Enters (build x) (aux m ks i) := by
  obtain ⟨k,a,hk,cmp⟩ := tall x
  intro e
  have h := into cmp e
  unfold aux at h
  split_ifs at h
  · exact notPack hk _ h
  all_goals
    obtain ⟨j,_⟩ := forcedDive _ _ _ _ (by omega : 0 < k) h
    exact j.elim0

theorem oldMatch {x : Old} {i : Fin (m+extra m ks)} (h : Enters (build x) (arms ks xs i)) :
    ∃ j : Fin m, i = j.castAdd _ ∧ Enters (build x) (build (xs j)) := by
  cases i using Fin.addCases with
  | left i => rw [arms_left] at h; exact ⟨i,rfl,h⟩
  | right i => rw [arms_right] at h; exact (notAux _ _ h).elim

end TreeThree.EJ
