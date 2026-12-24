import TreeThree.ShiftOne

/-! A single distinguished blue-containing side of a marked frame.
Its replay uses at most two extra vertices and distinguishes a second
copy of the tag by the forbidden three-vertex pattern. -/
namespace TreeThree.Eight
open NativeBranches FundingShapes
open EJ (Has into hasRoot rootChild)
open T5 (pair Good arms)

inductive Slot (z K : Bi) where
  | empty
  | normal (m : Bi) (blue : Has m) (no : ¬ Enters K m) (free : ¬ Enters z m)
  | extra

namespace Slot
variable {z K w a : Bi}

open Classical in
noncomputable def code : Slot z K → Bi
  | .empty => leaf B
  | .normal m _ _ _ => pair (leaf B) m
  | .extra => if Has K then unary C K else pair K (leaf B)

def cost : Slot z K → Nat
  | .empty => 0
  | .normal m _ _ _ => m.nodes.length
  | .extra => z.nodes.length

def Rel : Slot z K → Slot z K → Prop
  | .empty, _ => True
  | .normal m _ _ _, .normal v _ _ _ => Enters m v
  | .normal m _ _ _, .extra => Enters m z
  | .extra, .extra => True
  | _, _ => False

def OK (a : Bi) : Slot z K → Prop
  | .normal m _ _ _ => Good a m
  | _ => True

theorem blue (s : Slot z K) : Has s.code := by
  cases s with
  | empty => exact EChain.self _
  | normal m _ _ _ => exact T5Wide.pairMark _ _
  | extra =>
    rw [code]
    split
    next b => exact into b (SevenArms.up _)
    exact rootChild (a:=arms K (fun _ : Fin 1 => leaf B)) 1

theorem good (hk : Good a K) (ha : Good a (leaf B)) {s : Slot z K} (ok : s.OK a) :
    Good a s.code := by
  cases s with
  | empty => exact ha
  | normal m _ _ _ => exact SevenCode.goodPair ha ok
  | extra =>
    rw [code]
    split
    · exact Good.node (cs:=fun _ : Fin 1 => K) (fun _ => hk)
    exact SevenCode.goodPair hk ha

private theorem pairSize (K : Bi) : (pair K (leaf B)).nodes.length = K.nodes.length+2 := by
  rw [pair,T5.frame,GoucherSize.sizeGraft]
  have h : (leaf B).nodes.length = 1 := rfl
  have eq : arms K (fun _ : Fin 1 => leaf B) 1 = leaf B := rfl
  simp [List.finRange,List.ofFn_succ,h,eq]
  omega

theorem extraSize (sz : K.nodes.length = 3) :
    4 ≤ (extra (z:=z) (K:=K)).code.nodes.length ∧
      (extra (z:=z) (K:=K)).code.nodes.length ≤ 5 := by
  rw [code]
  split
  · rw [T5.unarySize,sz]; decide
  rw [pairSize,sz]; decide

theorem min (sz : K.nodes.length = 3) (s : Slot z K) :
    1 ≤ s.code.nodes.length ∧ (s.code.nodes.length = 1 → s = .empty) := by
  refine ⟨List.length_pos_of_mem s.code.root,?_⟩
  cases s with
  | empty => exact fun _ => rfl
  | normal m _ _ _ =>
    change (Greens.low m).nodes.length = 1 → _
    rw [GreensLow.size]
    omega
  | extra =>
    have := (extraSize (z:=z) sz).1
    omega

theorem fee (sz : K.nodes.length = 3) (zt : (unary B w).nodes.length = 4)
    (s : Slot (unary B w) K) : s.code.nodes.length ≤ s.cost+2 := by
  cases s with
  | empty => exact (by decide : 1 ≤ 2)
  | normal m _ _ _ => exact (GreensLow.size m).le
  | extra =>
    rw [cost,zt]
    exact (extraSize sz).2.trans (by decide)

theorem free (sz : K.nodes.length = 3) (zt : (unary B w).nodes.length = 4)
    (s : Slot (unary B w) K) : ¬ Enters (unary B w) s.code := by
  have tiny : ¬ Enters (unary B w) (leaf B) := by
    intro e
    have h : (unary B w).nodes.length ≤ 1 := EChain.mono e
    omega
  have short : ¬ Enters (unary B w) K := by
    intro e
    have := EChain.mono e
    omega
  cases s with
  | empty => exact tiny
  | normal m _ _ no =>
    intro e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact tiny dive
    exact no dive
  | extra =>
    rw [code]
    split
    · intro e
      rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨_,dive⟩
      · contradiction
      exact short dive
    intro e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact short dive
    exact tiny dive

theorem noNormal {m : Bi} (sz : K.nodes.length = 3) (no : ¬ Enters K m) :
    ¬ Enters (unary C K) (pair (leaf B) m) := by
  have block {i : Fin 2} (e : Enters K (arms (leaf B) (fun _ : Fin 1 => m) i)) : False := by
    rcases EJPrelude.twoCases i with rfl|rfl
    · have h : K.nodes.length ≤ 1 := EChain.mono e
      omega
    exact no e
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,_,_,sub⟩|⟨i,dive⟩
  · exact block (sub 0)
  exact block (into (SevenArms.up _) dive)

theorem limit (sz : K.nodes.length = 3) (s : Slot z K) :
    s.code.nodes.length ≤ 5 ∨ ¬ Enters (unary C K) s.code := by
  cases s with
  | empty => exact .inl (by decide : 1 ≤ 5)
  | normal m _ no _ => exact .inr (noNormal sz no)
  | extra => exact .inl (extraSize sz).2

theorem extraMark (z K : Bi) : Enters (unary C K) (extra (z:=z) (K:=K)).code := by
  rw [code]
  split
  · exact EChain.self _
  exact SevenArms.rise (xs:=arms K (fun _ : Fin 1 => leaf B)) (i:=0) (EChain.self _)

private theorem normalExtra {m : Bi} (sz : K.nodes.length = 3) (b : Has m)
    (e : Enters (Greens.low m) (extra (z:=unary B w) (K:=K)).code) :
    Enters m (unary B w) := by
  rw [code] at e
  split at e
  · obtain ⟨_,dive⟩ := forcedDive _ _ _ _ (by decide : 1 < 2) e
    have h : (Greens.low m).nodes.length ≤ K.nodes.length := EChain.mono dive
    rw [GreensLow.size] at h
    have := List.length_pos_of_mem m.root
    have small : Enters m (leaf B) := SevenArms.rev b (by change 1 = _; omega)
    exact into small (hasRoot _)
  next clear =>
    have land {i : Fin 2} (cmp : Enters m (arms K (fun _ : Fin 1 => leaf B) i)) :
        Enters m (unary B w) := by
      rcases EJPrelude.twoCases i with rfl|rfl
      · exact (clear (into b cmp)).elim
      exact into cmp (hasRoot _)
    rcases (constructorLaw ..).mp e with ⟨_,_,_,sub⟩|⟨i,dive⟩
    · exact land (sub 1)
    exact land (into (GreensLow.insert m) dive)

theorem reflect (sz : K.nodes.length = 3) {s t : Slot (unary B w) K}
    (e : Enters s.code t.code) : s.Rel t := by
  cases s with
  | empty => trivial
  | normal m b no f =>
    cases t with
    | empty =>
      have h : (Greens.low m).nodes.length ≤ 1 := EChain.mono e
      rw [GreensLow.size] at h
      omega
    | normal => exact GreensLow.reflect e
    | extra => exact normalExtra sz b e
  | extra =>
    cases t with
    | empty => exact (Nat.not_le_of_gt (show 1 < _ from
        (by decide : 1 < 4).trans_le (extraSize (z:=unary B w) sz).1) (EChain.mono e)).elim
    | normal m _ no _ => exact (noNormal sz no (into (extraMark _ _) e)).elim
    | extra => trivial

#print axioms blue
#print axioms good
#print axioms min
#print axioms fee
#print axioms free
#print axioms limit
#print axioms reflect
end Slot
end TreeThree.Eight
