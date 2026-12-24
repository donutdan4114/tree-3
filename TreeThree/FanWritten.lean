import TreeThree.FanState
import TreeThree.FanPrice

/-! A certificate stores the partition and a smaller certificate at each recursive slot. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open NativeComb (Mono leaf ident compose leafAt push)
open NativeBranches (graft real Enters constructorLaw)
open NativeAddresses (present)
open CompilerMarkers (marker pair pairKids enterChild embSize)
open MarkerRank (stem unary)
open BinSaturation (packed)
variable {n m d j k h : Nat} {S T U V : Mono} {f : Fin m → Mono}

variable {p : Fin m → Mono} {r : Nat} {X Y : Mono} {s : State d j h p}

structure Info (s : State d j h p) (X Y : Mono) : Prop where
  low : Low d (j-1) Y
  branch : Branch Y
  cost : Y.nodes.length ≤ rate h * X.nodes.length
  hit : Enters s.C Y
  big : s.C.nodes.length < Y.nodes.length
  avoid : ¬ Enters s.Z Y

structure Labels (s : State d j h p) {n : Nat} (f : Fin n → Mono)
    (L : Fin d → Option (Fin m × Fin n)) (W : Fin d → Fin d × Mono) : Prop where
  pad : ∀ b, L b = none → (W b).2 = leaf
  data : ∀ b k i, L b = some (k,i) →
    (W b).1.val = k.val ∧ (W b).2 = s.sub k (f i) ∧ Domain d (p k) (f i)

variable {g : Fin n → Mono} {L : Fin d → Option (Fin m × Fin n)}
  {W : Fin d → Fin d × Mono}

theorem Labels.miss (z : Labels s g L W) (b) : ¬ Enters s.A (W b).2 := by
  cases q : L b with
  | none =>
    rw [z.pad b q]
    exact fun e => Nat.not_le_of_lt (bigD s.hd s.da) (embSize e)
  | some v =>
    obtain ⟨_,eq,ok⟩ := z.data _ _ _ q
    rw [eq]
    exact ((s.sound _).1 _ ok).2.2.2.2

theorem Labels.rank (z : Labels s g L W) :
    Enters s.B (header d s.A s.B W) ∧ ¬ Enters s.C (header d s.A s.B W) ∧
      s.B.nodes.length < (header d s.A s.B W).nodes.length :=
  headerRank s.hd s.wb s.wc s.ab s.ba s.bc s.cb z.miss

theorem Labels.low (z : Labels s g L W) : Low d (j-1) (header d s.A s.B W) := by
  apply headerLow s.hd s.la s.lb
  intro b
  cases q : L b with
  | none => rw [z.pad b q]; exact lowLeaf s.hd
  | some v =>
    obtain ⟨_,eq,ok⟩ := z.data _ _ _ q
    rw [eq]; exact ((s.sound _).1 _ ok).1

theorem Labels.cost (z : Labels s g L W) (b k i) (u : L b = some (k,i)) :
    (W b).2.nodes.length ≤ rate h * (g i).nodes.length := by
  obtain ⟨_,eq,ok⟩ := z.data _ _ _ u
  rw [eq]; exact ((s.sound _).1 _ ok).2.2.2.1

theorem Labels.read {t : Nat} {g' : Fin t → Mono}
    {L' : Fin d → Option (Fin m × Fin t)} {W' : Fin d → Fin d × Mono}
    (z : Labels s g L W) (z' : Labels s g' L' W')
    (e : Enters (header d s.A s.B W) (header d s.A s.B W'))
    (b k i) (u : L b = some (k,i)) : ∃ l, L' b = some (k,l) ∧ Enters (g i) (g' l) := by
  obtain ⟨v,w⟩ := headerReflect s.wb s.ab s.ba z'.miss e b
  obtain ⟨tag,eq,ok⟩ := z.data _ _ _ u
  rw [eq] at w
  cases q : L' b with
  | none =>
    rw [z'.pad b q] at w
    exact False.elim (Nat.not_le_of_lt (bigD s.hd ((s.sound _).1 _ ok).2.1) (embSize w))
  | some a =>
    obtain ⟨k',l⟩ := a
    obtain ⟨tag',eq',ok'⟩ := z'.data _ _ _ q
    have kk : k=k' := Fin.ext (tag.symm.trans ((congrArg Fin.val v).trans tag'))
    subst k'
    rw [eq'] at w
    exact ⟨_,rfl,(s.sound _).2 _ _ ok ok' w⟩

inductive Written (s : State d j h p) : Mono → Mono → Prop where
  | make {X : Mono} {n k r : Nat} {g : Fin n → Mono} {R : Fin r → Option (Fin n)}
      {L : Fin d → Option (Fin m × Fin n)} {G : Fin r → Mono} {W : Fin d → Fin d × Mono}
      (out : Enters X (graft 0 g)) (into : Enters (graft 0 g) X)
      (mode : Mode (width d m) (live d j m) k r)
      (cover : Served p g r d R L) (label : Labels s g L W)
      (list : ∀ b v, L b = some v → r < k)
      (pad : ∀ a, R a = none → G a = s.C)
      (recStep : ∀ a i, R a = some i → Written s (g i) (G a))
      (value : Info s X (frame k G (header d s.A s.B W))) :
      Written s X (frame k G (header d s.A s.B W))

theorem Written.info (z : Written s X Y) : Info s X Y := by
  cases z with | make _ _ _ _ _ _ _ _ val => exact val

#print axioms Labels.miss
#print axioms Labels.rank
#print axioms Labels.low
#print axioms Labels.cost
#print axioms Labels.read
#print axioms Written.info
end TreeThree.FanCut
end
