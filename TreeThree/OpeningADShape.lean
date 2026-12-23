import TreeThree.OpeningHC
import TreeThree.GoucherPre
import TreeThree.GoucherReflect
import TreeThree.GoucherSize
import NativeChartOrder

/-! A centre has a nonempty collection of long and short markers
and an arbitrary forest of all-green trees. Comparing two centres
accounts for both kinds of markers before any ordinary branch. -/
namespace TreeThree.OpeningAD
open NativeBranches FundingShapes GoucherShape GoucherReflect
open NativeComb (Mono)

structure Centre where
  a : Nat
  b : Nat
  xs : List Mono
  pos : 0 < a+b

def Centre.k (s : Centre) := s.a+s.b
def Centre.n (s : Centre) := s.k+s.xs.length

def arm (s : Centre) (i : Fin s.n) : Bi :=
  if i.val < s.a then long else if h : i.val < s.k then leaf B else
    pureC (s.xs.get ⟨i.val-s.k,by have := i.isLt; unfold Centre.n at *; omega⟩)

def centre (s : Centre) : Bi := graft C (arm s)
def frame (L : List Centre) : Bi := graft C (fun i => centre (L.get i))

def Matches {α : Type} (R : α → α → Prop) (xs ys : List α) :=
  ∃ f : Fin xs.length → Fin ys.length, (∀ i j, f i = f j → i = j) ∧
    ∀ i, R (xs.get i) (ys.get (f i))

def Fits (s t : Centre) :=
  s.a ≤ t.a ∧ s.k ≤ t.k ∧ (s.k=t.k → Matches Enters s.xs t.xs)

theorem monoArm (s : Centre) (i : Fin s.xs.length) :
    arm s (Fin.natAdd s.k i) = pureC (s.xs.get i) := by
  have la : s.a ≤ s.k := Nat.le_add_right _ _
  rw [arm,if_neg (show ¬ (Fin.natAdd s.k i).val < s.a by simp; omega),
    dif_neg (show ¬ (Fin.natAdd s.k i).val < s.k by simp)]
  congr 2
  apply Fin.ext
  simp

theorem centreSize (s : Centre) :
    (centre s).nodes.length = 1 + 2*s.a + s.b + (s.xs.map (fun X => X.nodes.length)).sum := by
  let mass (T : Bi) := T.nodes.length
  have first (i : Fin s.a) :
      mass (arm s (Fin.castAdd s.xs.length (Fin.castAdd s.b i))) = 2 := by
    rw [arm, if_pos (by simp)]
    rfl
  have second (i : Fin s.b) :
      mass (arm s (Fin.castAdd s.xs.length (Fin.natAdd s.a i))) = 1 := by
    rw [arm, if_neg (by simp), dif_pos (by simp [Centre.k])]
    rfl
  have last : (List.ofFn (fun i : Fin s.xs.length => mass (arm s (Fin.natAdd s.k i)))) =
      s.xs.map (fun X => X.nodes.length) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_ofFn,monoArm,List.getElem_map]
      rfl
  rw [centre,GoucherSize.sizeGraft,List.finRange,List.map_ofFn]
  change 1+(List.ofFn (fun i : Fin (s.k+s.xs.length) => mass (arm s i))).sum = _
  rw [List.ofFn_add,List.sum_append,last]
  unfold Centre.k
  rw [List.ofFn_add,List.sum_append]
  simp only [first,second,List.ofFn_const,List.sum_replicate_nat]
  omega

theorem frameSize (L : List Centre) :
    (frame L).nodes.length = 1 + (L.map (fun s => (centre s).nodes.length)).sum := by
  rw [frame,GoucherSize.sizeGraft]
  congr 2
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem tagged (s : Centre) :
    ∃ u, At (centre s) [] u ∧ (centre s).colour u = B := by
  let i : Fin s.n := ⟨0, Nat.lt_of_lt_of_le s.pos (Nat.le_add_right s.k _)⟩
  refine ⟨[i.val], (atArm C (arm s) i []).mpr (arm s i).root,?_⟩
  apply (labelArm C (arm s) i []).trans
  rw [arm,dif_pos (show i.val < s.k from s.pos)]
  split <;> rfl

theorem noGreen {S : Bi} (tag : ∃ u, At S [] u ∧ S.colour u = B) (X : Mono) :
    ¬ Enters S (pureC X) := by
  obtain ⟨u,hu,c⟩ := tag
  rintro ⟨f⟩
  have bad : C = B := (f.label hu).trans c
  contradiction

theorem noArm (s t : Centre) (i : Fin t.n) : ¬ Enters (centre s) (arm t i) := by
  have pos : 0 < s.n := Nat.lt_of_lt_of_le s.pos (Nat.le_add_right s.k _)
  rw [arm]
  split
  · intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩|⟨_,h⟩
    · contradiction
    exact noLeaf pos h
  split
  · exact noLeaf pos
  exact noGreen (tagged s) _

private theorem bound {m n p q : Nat} (f : Fin m → Fin n)
    (inj : ∀ i j, f i = f j → i = j) (size : p ≤ m)
    (hit : ∀ i, i.val < p → (f i).val < q) : p ≤ q := by
  let idx (i : Fin p) : Fin m := ⟨i.val,Nat.lt_of_lt_of_le i.isLt size⟩
  let g (i : Fin p) : Fin q := ⟨(f (idx i)).val,hit (idx i) i.isLt⟩
  apply NativeChildren.finiteInjection g
  intro i j eq
  have cap := congrArg Fin.val eq
  have same := congrArg Fin.val (inj (idx i) (idx j) (Fin.ext cap))
  exact Fin.ext same

theorem centreFits {s t : Centre} (e : Enters (centre s) (centre t)) : Fits s t := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,hit⟩ | ⟨i,dive⟩
  · have agg : s.k ≤ s.n := Nat.le_add_right _ _
    have lo : s.a ≤ s.k := Nat.le_add_right _ _
    have hi : t.a ≤ t.k := Nat.le_add_right _ _
    have blue (i : Fin s.n) (h : i.val < s.k) : (f i).val < t.k := by
      apply Classical.byContradiction
      intro bad
      have cmp := hit i
      rw [arm,arm,if_neg (by omega : ¬(f i).val < t.a),dif_neg bad] at cmp
      have tag : (arm s i).colour [] = B := by
        rw [arm,dif_pos h]
        split <;> rfl
      exact noGreen (S:=arm s i) ⟨[],(arm s i).root,tag⟩ _ cmp
    have strong (i : Fin s.n) (h : i.val < s.a) : (f i).val < t.a := by
      apply Classical.byContradiction
      intro bad
      have cmp := hit i
      rw [arm,if_pos h,arm,if_neg bad,dif_pos (blue i (by omega))] at cmp
      exact noLeaf (by decide : 0 < 1) cmp
    refine ⟨bound f inj (lo.trans agg) strong,bound f inj agg blue,?_⟩
    intro eq
    have free (i : Fin s.n) (real : s.k ≤ i.val) : t.k ≤ (f i).val := by
      apply Classical.byContradiction
      intro full
      let a (j : Fin (s.k+1)) : Fin s.n := if h : j.val < s.k then ⟨j.val,by omega⟩ else i
      have one (j : Fin (s.k+1)) : (f (a j)).val < t.k := by
        unfold a
        split
        · apply blue
          exact ‹j.val < s.k›
        omega
      have smaller := NativeChildren.finiteInjection (fun j => (⟨(f (a j)).val,one j⟩ : Fin t.k))
        (by
          intro j l h
          have cap := congrArg Fin.val h
          have eq' := congrArg Fin.val (inj (a j) (a l) (Fin.ext cap))
          unfold a at eq'
          split at eq' <;> split at eq' <;> apply Fin.ext <;> (try dsimp only at eq') <;> omega)
      omega
    let src (i : Fin s.xs.length) : Fin s.n := Fin.natAdd s.k i
    have safe (i : Fin s.xs.length) : t.k ≤ (f (src i)).val :=
      free _ (by simp [src])
    let g (i : Fin s.xs.length) : Fin t.xs.length :=
      ⟨(f (src i)).val-t.k, by have h := (f (src i)).isLt; unfold Centre.n at h; have := safe i; omega⟩
    have dst (i : Fin s.xs.length) : f (src i) = Fin.natAdd t.k (g i) := by
      apply Fin.ext
      simp [g, Nat.add_sub_of_le (safe i)]
    refine ⟨g,?_,?_⟩
    · intro i j h
      have same := inj (src i) (src j) ((dst i).trans (by rw [h, ←dst]))
      have val := congrArg Fin.val same
      simp [src] at val
      exact Fin.ext val
    · intro i
      have cmp := hit (src i)
      rw [dst,monoArm,monoArm] at cmp
      exact (FundingTail.pureOrder ..).mp cmp
  · exact (noArm s t i dive).elim

theorem frameFits {L M : List Centre} (positive : 0 < L.length)
    (e : Enters (frame L) (frame M)) : Matches Fits L M := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,hit⟩|⟨i,dive⟩
  · exact ⟨f,inj,fun j => centreFits (hit j)⟩
  let z : Fin L.length := ⟨0,positive⟩
  rcases (constructorLaw ..).mp dive with ⟨_,f,_,hit⟩ | ⟨j,h⟩
  · exact (noArm _ _ _ (hit z)).elim
  exact (noArm _ _ j (branch (k:=fun i => centre (L.get i)) (t:=C) z h)).elim

#print axioms centreFits
#print axioms frameFits
end TreeThree.OpeningAD
