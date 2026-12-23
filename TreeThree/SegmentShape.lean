import TreeThree.SpineJoin

/-! A long blue arm marks each boundary between consecutive segments
of rows. The bottom body contains only short blue arms. -/
namespace TreeThree.Segment
open NativeBranches FundingShapes GoucherShape GoucherReflect Spine

def «seal» (S : Bi) := fork C long S

inductive Form : Nat → Nat → Bi → Prop where
  | bottom {b : Nat} {X : NativeComb.Mono} (pos : 0 < 0+b) : Form 0 0 (body 0 b X)
  | step {r k : Nat} {S : Bi} (n : Nat) (h : Form r k S) : Form r (k+1) (row n S)
  | boundary {r k : Nat} {S : Bi} (h : Form r k S) : Form (r+1) 0 («seal» S)

theorem sealSize (S : Bi) : («seal» S).nodes.length = S.nodes.length+3 := by
  rw [«seal», fork, GoucherSize.sizeGraft]
  have small : long.nodes.length = 2 := rfl
  simp [List.finRange, List.ofFn_succ, small]
  omega

variable {r s k l m n : Nat} {S T : Bi}

private def pair (S : Bi) (i : Fin 2) := if i.val = 0 then long else S

theorem lowerSeal (e : Enters («seal» S) T) : Enters S T :=
  branch (k:=pair S) (t:=C) 1 e

theorem Form.noKid {a b : Nat} {X : NativeComb.Mono} (h : Form r k S)
    (i : Fin (a+b+1)) : ¬ Enters S (kids a b X i) := by
  induction h with
  | bottom pos => exact noBodyDive pos i
  | step _ _ ih => exact fun cmp => ih (lowerArm cmp)
  | boundary _ ih => exact fun cmp => ih (lowerSeal cmp)

theorem Form.noBlue (h : Form r k S) : ¬ Enters S (leaf B) :=
  h.noKid (a:=0) (b:=1) (X:=NativeComb.leaf) 0

theorem Form.noLong (h : Form r k S) : ¬ Enters S long :=
  h.noKid (a:=1) (b:=0) (X:=NativeComb.leaf) 0

/-- A chosen continuation enters a target child, also when the whole
source graft dives into just one child. -/
private theorem child {p q : Nat} {u : Fin p → Bi} {v : Fin q → Bi}
    (i : Fin p) (eq : u i = S) (cmp : Enters (graft C u) (graft C v)) :
    ∃ j, Enters S (v j) := by
  subst S
  rcases (constructorLaw ..).mp cmp with ⟨_,f,_,hit⟩ | ⟨j,dive⟩
  · exact ⟨f i, hit i⟩
  · exact ⟨j, branch i dive⟩

private theorem intoSeal {p : Nat} {u : Fin p → Bi} (hs : Form r k S)
    (i : Fin p) (eq : u i = S) (cmp : Enters (graft C u) («seal» T)) : Enters S T := by
  obtain ⟨j,h⟩ := child (u:=u) (v:=pair T) i eq cmp
  rw [pair] at h
  split at h
  · exact (hs.noLong h).elim
  exact h

theorem reflectSeal (hs : Form r k S) (ht : Form r l T)
    (cmp : Enters («seal» S) («seal» T)) : Enters S T := by
  cases ht <;> exact intoSeal (u:=pair S) hs 1 rfl cmp

private theorem rowCases (hs : Form r k S) (cmp : Enters (row m S) (row n T)) :
    (m ≤ n ∧ Enters S T) ∨ Enters (row m S) T := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩ | ⟨i,dive⟩
  · have last := hit (Fin.last m)
    rw [lastArm, arms] at last
    split at last
    · exact (hs.noBlue last).elim
    exact Or.inl ⟨Nat.le_of_succ_le_succ (NativeChildren.finiteInjection f inj), last⟩
  · rw [arms] at dive
    split at dive
    · exact (hs.noBlue (lowerArm dive)).elim
    exact Or.inr dive

/-- Both children of a seal need the sole non-leaf branch of a plain
row, so the seal can only dive into the continuation. -/
private theorem skipRow (hs : Form r k S) (cmp : Enters («seal» S) (row n T)) :
    Enters («seal» S) T := by
  rcases (constructorLaw C C (pair S) (arms n T)).mp cmp with
    ⟨_,f,inj,hit⟩ | ⟨i,dive⟩
  · have first : Enters long (arms n T (f 0)) := hit 0
    have last : Enters S (arms n T (f 1)) := hit 1
    rw [arms] at first last
    split at first
    · exact (noLeaf (by decide : 0 < 1) first).elim
    split at last
    · exact (hs.noBlue last).elim
    have eq : f 0 = f 1 := Fin.ext (by omega)
    exact ((by decide : (0 : Fin 2) ≠ 1) (inj 0 1 eq)).elim
  · rw [arms] at dive
    split at dive
    · exact (hs.noBlue (lowerSeal dive)).elim
    exact dive

/-- Count boundaries first, then rows above the outermost boundary. -/
theorem order (hs : Form r k S) (ht : Form s l T) (cmp : Enters S T) :
    r < s ∨ (r = s ∧ k ≤ l) := by
  induction ht generalizing r k S with
  | @bottom b X pos =>
    cases hs with
    | bottom => omega
    | @step _ _ U m hu =>
      obtain ⟨j,hit⟩ := child (v:=kids 0 b X) (Fin.last m) (lastArm m U) cmp
      exact (hu.noKid j hit).elim
    | @boundary _ _ U hu =>
      obtain ⟨j,hit⟩ := child (u:=pair U) (v:=kids 0 b X) 1 (rfl : pair U 1 = U) cmp
      exact (hu.noKid j hit).elim
  | @step s l T n ht ih =>
    cases hs with
    | bottom => omega
    | @step _ _ U m hu =>
      rcases rowCases hu cmp with ⟨_,hit⟩ | dive
      · have := ih hu hit
        omega
      · have := ih (.step m hu) dive
        omega
    | boundary hu =>
      have := ih (.boundary hu) (skipRow hu cmp)
      omega
  | @boundary s l T ht ih =>
    cases hs with
    | bottom => omega
    | @step _ _ U m hu =>
      have := ih hu (intoSeal hu (Fin.last m) (lastArm m U) cmp)
      omega
    | @boundary _ _ U hu =>
      have := ih hu (intoSeal (u:=pair U) hu 1 rfl cmp)
      omega

theorem reflectRow (hs : Form r k S) (ht : Form r k T)
    (cmp : Enters (row m S) (row n T)) : m ≤ n ∧ Enters S T := by
  rcases rowCases hs cmp with hit | dive
  · exact hit
  · have := order (.step m hs) ht dive
    omega

#print axioms order
#print axioms reflectRow
#print axioms reflectSeal
end TreeThree.Segment
