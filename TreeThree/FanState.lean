import TreeThree.FanFrameSafe
import TreeThree.FanPartition

/-! A state for one avoided tree, including the codes for its children. -/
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

variable {p : Fin m → Mono} {X Y A B C Z : Mono}

def Sound (d j h : Nat) (P Z : Mono) (F : Mono → Mono) : Prop :=
  (∀ X, Domain d P X → Low d (j-1) (F X) ∧ Enters (D d 1) (F X) ∧
      Branch (F X) ∧ (F X).nodes.length ≤ rate h * X.nodes.length ∧ ¬ Enters Z (F X)) ∧
    ∀ X Y, Domain d P X → Domain d P Y → Enters (F X) (F Y) → Enters X Y

def width (d m : Nat) := if m < d then d-1 else d
def live (d j m : Nat) := if m < d then d-1 else j-1

structure State (d j h : Nat) {m : Nat} (p : Fin m → Mono) where
  hd : 7 ≤ d
  hj : 2 ≤ j
  le : j ≤ d
  md : m ≤ d
  low : Low d (j-1) (graft 0 p)
  A : Mono
  B : Mono
  C : Mono
  Z : Mono
  b : B = bump (width d m) (live d j m) A
  c : C = bump (width d m) (live d j m) B
  z : Z = bump (width d m) (live d j m) C
  cost : 1+d*C.nodes.length+d+d+(d+2)^2*(A.nodes.length+B.nodes.length+1)*10 ≤ rate h
  la : Low d (j-1) A
  da : Enters (D d 1) A
  sub : Fin m → Mono → Mono
  sound : ∀ i, Sound d j h (p i) A (sub i)

theorem arity (no : ¬ Enters (marker (d+1) 1) (graft 0 f)) : m ≤ d := by
  by_contra bad
  apply no
  let q := Fin.castLE (by omega : d+1 ≤ m)
  exact (constructorLaw ..).mpr (.inl ⟨rfl,q,fun _ _ e =>
    Fin.ext (congrArg (@Fin.val m) e),fun _ => leafAt _⟩)

theorem bigD (hd : 7 ≤ d) (u : Enters (D d 1) T) : 1 < T.nodes.length := by
  let i : Fin d := ⟨0,by omega⟩
  have lt := (shrink (arms d 1 edge) i).trans_le (embSize u)
  exact lt_of_le_of_lt (embSize (leafAt _)) lt

theorem Domain.down {P : Mono} (a : Domain d P X) (e : Enters Y X) : Domain d P Y :=
  ⟨fun u => a.1 (compose u e),fun u => a.2 (compose u e)⟩

variable (s : State d j h p)
include s

theorem State.hn : 4 ≤ width d m := by
  unfold width
  have := s.hd
  split <;> omega

theorem State.ha : 1 ≤ live d j m := by
  unfold live
  have := s.hd
  have := s.hj
  split <;> omega

theorem State.an : live d j m ≤ width d m := by
  unfold live width
  have := s.le
  split <;> omega

theorem State.nd : width d m ≤ d := by have := s.hd; unfold width; split <;> omega

theorem State.ad : width d m = d → live d j m ≤ j-1 := by
  unfold live width
  have := s.hd
  split <;> omega

theorem State.ab : Enters s.A s.B := by rw [s.b]; exact bumpIn s.ha s.an

theorem State.bc : Enters s.B s.C := by rw [s.c]; exact bumpIn s.ha s.an

theorem State.ba : ¬ Enters s.B s.A := by
  rw [s.b]; exact fun e => Nat.not_le_of_lt (bumpStrict s.ha s.an) (embSize e)

theorem State.cb : ¬ Enters s.C s.B := by
  rw [s.c]; exact fun e => Nat.not_le_of_lt (bumpStrict s.ha s.an) (embSize e)

theorem State.zc : ¬ Enters s.Z s.C := by
  rw [s.z]; exact fun e => Nat.not_le_of_lt (bumpStrict s.ha s.an) (embSize e)

theorem State.lb : Low d (j-1) s.B := by
  rw [s.b]; exact bumpLow s.hd s.hj s.le s.nd s.ad s.la

theorem State.lc : Low d (j-1) s.C := by
  rw [s.c]; exact bumpLow s.hd s.hj s.le s.nd s.ad s.lb

theorem State.lz : Low d (j-1) s.Z := by
  rw [s.z]; exact bumpLow s.hd s.hj s.le s.nd s.ad s.lc

theorem State.wb : Wide s.B := by rw [s.b]; exact bumpWide s.hn

theorem State.wc : Wide s.C := by rw [s.c]; exact bumpWide s.hn

#print axioms arity
#print axioms bigD
#print axioms Domain.down
#print axioms State.hn
#print axioms State.ha
#print axioms State.an
#print axioms State.nd
#print axioms State.ad
#print axioms State.ab
#print axioms State.bc
#print axioms State.ba
#print axioms State.cb
#print axioms State.zc
#print axioms State.lb
#print axioms State.lc
#print axioms State.lz
#print axioms State.wb
#print axioms State.wc
end TreeThree.FanCut
end
