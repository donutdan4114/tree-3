import TreeThree.FanHeader
import TreeThree.FanCode

/-! Markers with a fixed number of nonleaf slots. At degree d any
root-aligned copy of D d j would inject j nonleaves into those slots.
The initial marker is a binary list terminated by D d 1. -/
namespace TreeThree.FanCut
open NativeComb (Mono leaf ident compose leafAt)
open NativeBranches (graft Enters constructorLaw)
open CompilerMarkers (pair pairKids sizePair enterChild embSize listCode containsBar)
variable {n a d j m L : Nat} {T : Mono} {g : Fin n → Mono} {Ts : Fin m → Mono}

def slots (n a : Nat) (T : Mono) (i : Fin n) := if i.val < a then T else leaf

def bump (n a : Nat) (T : Mono) := graft 0 (slots n a T)

theorem lowLeaf (hd : 7 ≤ d) : Low d j leaf :=
  Low.small (by omega) BinaryBudget.binaryLeaf

theorem lowGraft (_hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d) (nd : n ≤ d)
    (ad : n=d → a ≤ j-1) (good : ∀ i, Low d (j-1) (g i))
    (tail : ∀ i, a ≤ i.val → g i = leaf) : Low d (j-1) (graft 0 g) := by
  by_cases h : n=d
  · have few := ad h
    constructor
    · intro e
      obtain ⟨i,u⟩ := (CompilerMarkers.smallConstructor g (by omega : n < d+1) 0).mp e
      exact (good i).1 u
    intro jl e
    rcases (constructorLaw ..).mp e with ⟨_,f,inj,all⟩|⟨i,u⟩
    · have hits (i : Fin j) : (f (Fin.castLE le i)).val < a := by
        apply Nat.lt_of_not_ge
        intro late
        have q := all (Fin.castLE le i)
        rw [tail _ late] at q
        have eq : arms d (j-1+1) edge (Fin.castLE le i) = edge := by
          have fit : (Fin.castLE le i).val < j-1+1 := by
            rw [Nat.sub_add_cancel (by omega)]
            exact i.isLt
          rw [arms,if_pos fit,ite_self]
        rw [eq] at q
        exact (by decide : ¬ (2:Nat) ≤ 1) (embSize q)
      let p : Fin j → Fin a := fun i => ⟨_,hits i⟩
      have bound : j ≤ a := NativeChildren.finiteInjection p (by
        intro i k ik
        apply Fin.castLE_injective le
        apply inj
        exact Fin.ext (congrArg (@Fin.val a) ik))
      omega
    exact (good i).2 jl u
  exact Low.join (by omega) good

theorem lowD (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d) : Low d (j-1) (D d 1) := by
  have l : Low d (j-1) leaf := lowLeaf hd
  have b : Low d (j-1) edge := Low.stem (by omega) l 1
  apply lowGraft (g:=arms d 1 edge) (a:=1) hd hj le le_rfl (by omega)
  · intro i
    unfold arms
    split
    · exact b
    split
    · exact b
    exact l
  intro i hi
  simp [arms,show i.val ≠ 0 by omega,show ¬ i.val < 1 by omega]

theorem bumpLow (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d) (nd : n ≤ d)
    (ad : n=d → a ≤ j-1) (good : Low d (j-1) T) :
    Low d (j-1) (bump n a T) := by
  apply lowGraft hd hj le nd ad
  · intro i
    unfold slots
    split
    · exact good
    exact lowLeaf hd
  intro i hi
  exact if_neg (Nat.not_lt.mpr hi)

theorem bumpWide (hn : 4 ≤ n) : Wide (bump n a T) :=
  ⟨_,hn,slots n a T,rfl⟩

theorem bumpStrict (ha : 1 ≤ a) (an : a ≤ n) :
    T.nodes.length < (bump n a T).nodes.length := by
  let i : Fin n := ⟨0,by omega⟩
  have h := shrink (slots n a T) i
  rw [slots,if_pos (show i.val < a from ha)] at h
  exact h

theorem bumpIn (ha : 1 ≤ a) (an : a ≤ n) : Enters T (bump n a T) := by
  let i : Fin n := ⟨0,by omega⟩
  apply enterChild T (slots n a T) i
  rw [slots,if_pos (show i.val < a from ha)]
  exact ident _

theorem bumpSize (n a : Nat) (T : Mono) :
    (bump n a T).nodes.length ≤ (n+1)*T.nodes.length := by
  rw [bump,price,Nat.succ_mul]
  have q := MarkerRank.positive T
  have l : ∑ i, (slots n a T i).nodes.length ≤ ∑ _i : Fin n, T.nodes.length := by
    apply Finset.sum_le_sum
    intro i _
    unfold slots
    split
    · exact le_rfl
    exact q
  simp at l
  omega

def baseJoin (d : Nat) {m : Nat} (Ts : Fin m → Mono) :=
  listCode (D d 1) (List.ofFn Ts)

theorem baseLow (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d)
    (good : ∀ i, Low d (j-1) (Ts i)) : Low d (j-1) (baseJoin d Ts) := by
  have each : ∀ x ∈ List.ofFn Ts, Low d (j-1) x := by
    intro x m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact good i
  unfold baseJoin
  generalize List.ofFn Ts = xs at *
  induction xs with
  | nil => exact lowD hd hj le
  | cons x xs ih =>
    exact Low.pair (by omega) (each x (.head _)) (ih (fun u m => each u (.tail _ m)))

theorem baseIn (d : Nat) (Ts : Fin m → Mono) : Enters (D d 1) (baseJoin d Ts) :=
  containsBar _ _

theorem baseChild (d : Nat) (Ts : Fin m → Mono) (i : Fin m) :
    Enters (Ts i) (baseJoin d Ts) := by
  have mem : Ts i ∈ List.ofFn Ts := List.mem_ofFn.mpr ⟨i,rfl⟩
  unfold baseJoin
  generalize List.ofFn Ts = xs at *
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · exact enterChild _ (pairKids _ _) 0 (ident _)
    exact enterChild _ (pairKids _ _) 1 (ih h)

theorem baseSize (d : Nat) (fit : ∀ i, (Ts i).nodes.length ≤ L) :
    (baseJoin d Ts).nodes.length ≤ (D d 1).nodes.length + m*(1+L) := by
  have each : ∀ x ∈ List.ofFn Ts, x.nodes.length ≤ L := by
    intro x m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact fit i
  unfold baseJoin
  suffices ∀ xs : List Mono, (∀ x ∈ xs, x.nodes.length ≤ L) →
      (listCode (D d 1) xs).nodes.length ≤ (D d 1).nodes.length + xs.length*(1+L) by
    simpa only [List.length_ofFn] using this _ each
  intro xs
  induction xs with
  | nil => simp [listCode]
  | cons x xs ih =>
    intro all
    have a := all x (.head _)
    have b := ih (fun u m => all u (.tail _ m))
    rw [listCode,sizePair,List.length_cons,Nat.succ_mul]
    omega

#print axioms lowLeaf
#print axioms lowGraft
#print axioms lowD
#print axioms bumpLow
#print axioms bumpWide
#print axioms bumpStrict
#print axioms bumpIn
#print axioms bumpSize
#print axioms baseLow
#print axioms baseIn
#print axioms baseChild
#print axioms baseSize
end TreeThree.FanCut
