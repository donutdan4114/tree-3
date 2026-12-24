import TreeThree.FanFinal

/-! Every optimum uses all the levels in order. Each level starts at full cost. -/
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

open Phase (Best Block Extends)
variable {s : Nat} {xs : List (Tree 1)}

theorem extendLevel (hd : 7 ≤ d) (i j : Nat) :
    Extends (fun X => Low d j (present X) ∧ Enters (D d i) (present X)) := by
  intro X p
  let Y := stem 1 (present X)
  have e : Enters (present X) Y :=
    enterChild _ (fun _ : Fin 1 => present X) 0 (ident _)
  refine ⟨real Y,⟨dive (back _) (p.1.pad hd 1),compose p.2 (compose e (own _))⟩,?_,?_⟩
  · change (stem 1 (present X)).nodes.length = _
    rw [MarkerRank.stemSize,NativeAddresses.size]; omega
  exact RayShape.convertE.mp (compose e (own _))

theorem fullBlock (hd : 7 ≤ d) (lo : 1 ≤ j) (le : j ≤ d) (large : 1000*d ≤ s)
    (opt : Best s (H d j) xs) : Block s (H d j) xs := by
  have ok : Low d j (D d j) := by
    by_cases p : j = 1
    · subst j
      exact lowD (j:=2) hd le_rfl (by omega)
    exact (dLevel hd (by omega) le).1
  exact Phase.block (extendLevel hd j j) opt
    (x:=real (D d j)) ⟨dive (back _) ok,own _⟩
    ((dSize _ _).trans (by omega))

def Ordered (d : Nat) : Nat → Nat → List (Tree 1) → Prop
  | 0, _, xs => xs = []
  | j+1, s, xs =>
    ∃ pre tail, xs = pre ++ tail ∧ Block s (H d (j+1)) pre ∧ Ordered d j (s+pre.length) tail

theorem forced (hd : 7 ≤ d) (lo : 1 ≤ j) (le : j ≤ d) (large : 1000*d ≤ s)
    (opt : Best s (classAt d j) xs) : Ordered d j s xs := by
  induction j,lo using Nat.le_induction generalizing s xs with
  | base =>
    rw [firstClass] at opt
    exact ⟨xs,[],(List.append_nil _).symm,fullBlock hd le_rfl le large opt,rfl⟩
  | succ i hi ih =>
    obtain ⟨pre,tail,eq,u,v⟩ := Phase.cut (belowClosed d (i+1))
      (pay hd _ _ (by omega) le large) (upperClass (by omega)) (lowerClass (by omega) le)
      (extendLevel hd 1 _) opt
    rw [Nat.add_sub_cancel] at v
    refine ⟨pre,tail,eq,fullBlock hd (by omega) le large u,?_⟩
    rw [u.2.2]
    exact ih (by omega) (by omega) v

theorem mandatory (hd : 7 ≤ d) (large : 1000*d ≤ s)
    (opt : Best s (MarkedCut.mid (d-1)) xs) : Ordered d d s xs := by
  rw [←middleClass (by omega : 1 ≤ d)] at opt
  exact forced hd (by omega) le_rfl large opt

#print axioms extendLevel
#print axioms fullBlock
#print axioms forced
#print axioms mandatory
end TreeThree.FanCut
end
