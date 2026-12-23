import TreeThree.LadderStep

/-! Reflection and size bounds for lifting one coding level. -/
namespace TreeThree.Ladder
open NativeBranches FundingShapes
open DModel (Obj raw Limited)
open scoped Classical

variable (s : Scheme) [Width]

theorem reflect (x y : Obj) (a : Pass s x) (b : Pass s y)
    (e : Enters (build s x) (build s y)) : Enters (raw x) (raw y) := by
  induction y generalizing x with
  | bare =>
    cases x with
    | bare =>
      rw [build] at e
      rcases shellCases s.v (empty s) (empty s) e with
        ⟨eq,f,inj,h⟩|⟨j,act,dive⟩
      · exact EJ.hasRoot _
      exact j.elim0
    | blue X cx =>
      rw [build,build] at e
      rcases shellCases s.v (plain s cx) (empty s) e with
        ⟨eq,f,inj,h⟩|⟨j,act,dive⟩
      · exact (f 0).elim0
      exact j.elim0
    | one xs =>
      rw [greenNode,build] at e
      rcases shellCases s.v (valid s a) (empty s) e with
        ⟨eq,f,inj,h⟩|⟨j,act,dive⟩
      · contradiction
      exact j.elim0
  | blue Y cy =>
    cases x with
    | bare =>
      rw [build,build] at e
      rcases shellCases s.v (empty s) (plain s cy) e with
        ⟨eq,f,inj,h⟩|⟨j,act,dive⟩
      · exact EJ.hasRoot _
      exact (cy (EJ.into s.hit act)).elim
    | blue X cx =>
      rw [build,build] at e
      rcases shellCases s.v (plain s cx) (plain s cy) e with
        ⟨eq,f,inj,h⟩|⟨j,act,dive⟩
      · exact (constructorLaw ..).mpr (.inl ⟨rfl,f,fun _ _ e => inj e,fun i => (h i).1⟩)
      exact (cy (EJ.into s.hit act)).elim
    | one xs =>
      rw [greenNode,build] at e
      rcases shellCases s.v (valid s a) (plain s cy) e with
        ⟨eq,f,inj,h⟩|⟨j,act,dive⟩
      · contradiction
      exact (cy (EJ.into s.hit act)).elim
  | one ys ih =>
    have recover (x : Obj) (a : Pass s x) {j}
        (act : Active s.v (branch s (ys j))) (dive : Enters (build s x) (branch s (ys j))) :
        Enters (raw x) (raw (.one ys)) := by
      rw [branch,if_pos ((markedIff s _).mp act)] at dive
      exact EJ.into (ih j x a (sub s b j) dive) (EJ.rootChild (a:=fun i => raw (ys i)) j)
    cases x with
    | bare =>
      rw [build,greenNode] at e
      rcases shellCases s.v (empty s) (valid s b) e with
        ⟨eq,f,inj,h⟩|⟨j,act,dive⟩
      · contradiction
      rw [←build] at dive
      exact recover _ a act dive
    | blue X cx =>
      rw [build,greenNode] at e
      rcases shellCases s.v (plain s cx) (valid s b) e with
        ⟨eq,f,inj,h⟩|⟨j,act,dive⟩
      · contradiction
      rw [←build] at dive
      exact recover _ a act dive
    | one xs =>
      rw [greenNode,greenNode] at e
      rcases shellCases s.v (valid s a) (valid s b) e with
        ⟨eq,f,inj,h⟩|⟨j,act,dive⟩
      · apply (constructorLaw ..).mpr
        refine .inl ⟨rfl,f,fun _ _ e => inj e,?_⟩
        intro i
        obtain ⟨cmp,inv⟩ := h i
        by_cases q : Active s.r (raw (ys (f i)))
        · have k := (markedIff s _).mp (inv ((markedIff s _).mpr q))
          change Enters (branch s (xs i)) (branch s (ys (f i))) at cmp
          rw [branch,if_pos k,branch,if_pos q] at cmp
          exact ih (f i) _ (sub s a i) (sub s b _) cmp
        · have k : ¬ Active s.r (raw (xs i)) :=
            fun z => q ((markedIff s _).mp (EJ.into ((markedIff s _).mpr z) cmp))
          change Enters (branch s (xs i)) (branch s (ys (f i))) at cmp
          rw [branch,if_neg k,branch,if_neg q] at cmp
          exact s.reflects _ _ k q cmp
      rw [←greenNode] at dive
      exact recover _ a act dive

def charge (v : Bi) := 1 + (width+3)*(v.nodes.length + 1)

theorem shellCost (v : Bi) {n : Nat} (c : Fin 2) (xs : Fin n → Bi) :
    (shell v c xs).nodes.length ≤ charge v + mass xs := by
  rw [size]
  have a : extra v c xs ≤ width+3 := by unfold extra goal; split <;> omega
  have b : (pad v c).nodes.length ≤ v.nodes.length+1 := by
    unfold pad
    split
    · omega
    exact (usize _).le
  have h := Nat.mul_le_mul a b
  unfold charge
  omega

omit [Width] in
private theorem sumBound {n : Nat} (k : Nat) (xs ys : Fin n → Bi)
    (h : ∀ i, (xs i).nodes.length ≤ k*(ys i).nodes.length) :
    mass xs ≤ k*mass ys := by
  unfold mass
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h a) ih

theorem buildCost (x : Obj) :
    (build s x).nodes.length ≤ (s.fee + charge s.v)*(raw x).nodes.length := by
  induction x with
  | bare =>
    rw [build]
    apply (shellCost ..).trans
    change charge s.v + 0 ≤ (s.fee + charge s.v)*1
    omega
  | blue X no =>
    rw [build]
    apply (shellCost ..).trans
    rw [raw,unary,GoucherSize.sizeGraft,Nat.mul_add,Nat.mul_one]
    have one : 1 ≤ s.fee + charge s.v := by unfold charge; omega
    exact Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ one)
  | one xs ih =>
    rw [greenNode]
    apply (shellCost ..).trans
    rw [raw,GoucherSize.sizeGraft,Nat.mul_add,Nat.mul_one]
    apply Nat.add_le_add (Nat.le_add_left _ _)
    apply sumBound _ _ (fun i => raw (xs i))
    intro i
    rw [branch]
    split
    · exact ih i
    exact (s.cost _).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

noncomputable def next : Scheme where
  r := fan (width+2) s.r
  v := fan (width+4) s.v
  fee := s.fee + charge s.v
  code := build s
  hit := EJ.into s.hit (fanUp _ (by omega))
  safe := DModel.limitedNode fun _ => s.safe
  cost := buildCost s
  avoid x ok := (protect s x ok).2
  good x ok := (protect s x ok).1
  reflects := reflect s

#print axioms reflect
#print axioms buildCost
end TreeThree.Ladder
