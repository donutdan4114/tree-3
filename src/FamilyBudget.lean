import FamilyReflection

namespace FamilyBudget

universe u
variable {q J : Nat} {α : Type u}

open NativeBranches NativeComb CompilerMarkers PairTags FamilyClassify PairContainers FamilyCode NativeChildren StandardTree

def M (q J : Nat) := 2*(ar J)^(6+3*(q*J))
def edge (q J : Nat) := 2+3*M q J+2*types q J
def unit (q J : Nat) := 4+(J+1)*M q J+2*edge q J

theorem markerCap {P : Patterns q} (fit : Fits J P) (k : Nat) (small : k≤level P) :
    (marker (ar J) k).nodes.length≤M q J := by
  have cap := totalBound P fit
  have lim : level P≤6+3*(q*J) := by unfold level; omega
  exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) (MarkerRank.sizeUpper (d:=ar J) (by unfold ar; omega) k)) (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by unfold ar; omega) (Nat.le_trans small lim)))

def budget (xs : List α) (i : Nat) (f : α → Nat) (b : Nat) := if h : i<xs.length then f (xs.get ⟨i,h⟩) else b

private theorem listCap (xs : List α) (f : α → Nat) (b n : Nat) :
    ((List.finRange n).map (fun i => budget xs i.val f b)).sum≤(xs.map f).sum+n*b := by
  induction n generalizing xs with
  | zero => simp [List.finRange]
  | succ n ih =>
    rw [List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
    cases xs with
    | nil => simp [budget,List.map_const',Function.comp_def,Nat.succ_mul,Nat.add_comm]
    | cons x xs =>
      have step (i : Fin n) : budget (x::xs) i.succ.val f b=budget xs i.val f b := by
        by_cases h : i.val<xs.length <;> simp [budget,h,Fin.val_succ,Nat.succ_lt_succ_iff]
      simp only [Function.comp_def,step,List.map_cons,List.sum_cons,Nat.succ_mul]
      have ze : budget (x::xs) 0 f b=f x := by simp [budget]
      rw [show ((0 : Fin (n+1)).val)=0 from rfl,ze]
      have e := ih xs; omega

private theorem sumBound (xs : List α) (f g : α → Nat) (h : ∀ x∈xs, f x≤g x) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem sidesCost (J : Nat) (P : Patterns q) (t : Point q) (z : StandardTree.Branch t → Mono)
    (fit : Fits J P) :
    ((List.finRange J).map (fun i => (side J P t z i).nodes.length)).sum≤
      ((regular P t).map (fun i => (z i).nodes.length)).sum+J*M q J := by
  have eq (i : Fin J) : (side J P t z i).nodes.length =
      budget (regular P t) i.val (fun j => (z j).nodes.length) (marker (ar J) (level P)).nodes.length := by
    unfold side budget; split <;> rfl
  simp only [eq]; exact Nat.le_trans (listCap ..) (Nat.add_le_add_left (Nat.mul_le_mul_left J (markerCap fit _ (Nat.le_refl _))) _)

private theorem listCost (bar : Mono) (xs : List α) (f : α → Mono) (g : α → Nat)
    (h : ∀ x∈xs, 1+(f x).nodes.length+bar.nodes.length≤g x) :
    (items bar (xs.map f)).nodes.length≤bar.nodes.length+(xs.map g).sum := by
  induction xs with
  | nil => simp [items]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,items,triSize,List.sum_cons]; omega

private theorem headsCost (J : Nat) (P : Patterns q) (t : Point q) (z : StandardTree.Branch t → Mono)
    (fit : Fits J P) :
    (top J P t z).nodes.length≤1+M q J+edge q J+
      ((classified P t).map (fun i => (z i).nodes.length+edge q J)).sum := by
  have cap := markerCap fit (level P-2) (Nat.sub_le ..)
  have bar := markerCap fit (level P-1) (Nat.sub_le ..)
  have small : (colour t).val<types q J := by have := (colour t).isLt; unfold types; omega
  have one : leaf.nodes.length=1 := rfl
  have tail := listCost (marker (ar J) (level P-1)) (classified P t) (entry J P t z)
    (fun i => (z i).nodes.length+edge q J) (by
      intro x _
      rw [entry,itemSize (tagRange _ _ fit _)]
      dsimp; unfold edge; omega)
  unfold top labels
  rw [items,triSize,fixed,itemSize small,one]
  unfold edge at *; omega

private theorem partition (P : Patterns q) (t : Point q) (f : StandardTree.Branch t → Nat) :
    ((regular P t).map f).sum+((classified P t).map f).sum=((branches t).map f).sum := by
  suffices a : ∀ xs : List (StandardTree.Branch t),
      ((xs.filter (fun j => (miss P t j).isNone)).map f).sum+
      ((xs.filter (fun j => (miss P t j).isSome)).map f).sum=(xs.map f).sum from a _
  intro xs; induction xs with
  | nil => simp
  | cons x xs ih => cases eq : miss P t x <;> simp [eq] <;> omega

theorem size {J : Nat} (P : Patterns q) (t : Point q) (fit : Fits J P) :
    (enc J P t).nodes.length+edge q J≤unit q J*mass t := by
  let z := recCode J P t
  let weight (i : StandardTree.Branch t) := (z i).nodes.length+edge q J
  have child (i : StandardTree.Branch t) : weight i≤unit q J*mass (pointAt t i) :=
    size _ (pointAt t i) (childFits fit t i)
  have out := sidesCost J P t z fit
  have hd := headsCost J P t z fit
  have less := sumBound (regular P t) (fun j => (z j).nodes.length) weight (fun _ _ => Nat.le_add_right ..)
  have both := partition P t weight
  have all := sumBound (branches t) weight (fun j => unit q J*mass (pointAt t j)) (fun j _ => child j)
  have dist (xs : List (StandardTree.Branch t)) :
      (xs.map (fun j => unit q J*mass (pointAt t j))).sum=unit q J*(xs.map (fun j => mass (pointAt t j))).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.mul_add]
  rw [dist] at all
  rw [unfoldCode,build,shell,MarkerRank.sizeGraft,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
  change 1+((top J P t z).nodes.length+((List.finRange J).map (fun i => (side J P t z i).nodes.length)).sum)+edge q J≤_
  rw [split t,Nat.mul_add,Nat.mul_one]
  change (top J P t z).nodes.length≤1+M q J+edge q J+((classified P t).map weight).sum at hd
  have cost : unit q J=4+(J*M q J+M q J)+2*edge q J := by unfold unit; rw [Nat.succ_mul]
  omega
termination_by mass t
decreasing_by exact smaller t _

theorem unitCap {q : Nat} (J : Nat) (big : 64≤J) (palette : q≤J) : unit q J≤(ar J)^(8*J^2) := by
  let d := ar J
  let h := 6+3*(q*J)
  have large : 4≤d := by dsimp [d,ar]; omega
  have mpos : 1≤M q J := by
    have pos : 0<(ar J)^h := Nat.pow_pos (by unfold ar; omega)
    change 1≤2*((ar J)^h); omega
  have sq : 4*d≤d^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right d large
  have high : d^2≤d^h := Nat.pow_le_pow_right (by omega) (by dsimp [h]; omega)
  have tags : 2*types q J≤M q J := by
    have base : q*(J+1)≤d*d := Nat.mul_le_mul (Nat.le_trans palette (by dsimp [d,ar]; omega)) (by dsimp [d,ar]; omega)
    rw [Nat.mul_succ,←Nat.pow_two] at base
    change 2*(q+q*J)≤2*d^h
    omega
  have cover : edge q J≤6*M q J := by unfold edge; omega
  have unitLe : unit q J≤(J+17)*M q J := by
    unfold unit; rw [Nat.add_mul,Nat.add_mul]; omega
  have coeff : (J+17)*2≤d^2 := by
    have small : (J+17)*2≤4*d := by dsimp [d,ar]; omega
    exact Nat.le_trans small sq
  have qj : q*J≤J^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_right J palette
  have jpos : 64^2≤J^2 := Nat.pow_le_pow_left big 2
  calc unit q J ≤ (J+17)*M q J := unitLe
       _ = ((J+17)*2)*d^h := by unfold M; rw [Nat.mul_assoc]
       _ ≤ d^2*d^h := Nat.mul_le_mul_right _ coeff
       _ = d^(2+h) := (Nat.pow_add ..).symm
       _ ≤ d^(8*J^2) := Nat.pow_le_pow_right (by omega) (by dsimp [h]; omega)

#print axioms size
#print axioms unitCap
end FamilyBudget
