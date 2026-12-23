import TreeThree.ELOneShape

/-! The mixed code needs at most five vertices per original vertex
and one per padding unit. The larger pure scale permits 61 copies. -/
namespace TreeThree.ELOne
open NativeBranches FundingShapes EJ
open EChain (amt)

private def mass {n : Nat} (f : Fin n → Bi) :=
  ((List.finRange n).map fun i => amt (f i)).sum

private theorem split {m n : Nat} (a : Fin m → Bi) (b : Fin n → Bi) :
    amt (graft C (EJ.join a b)) = 1 + (mass a + mass b) := by
  rw [amt,GoucherSize.sizeGraft]
  simp only [mass,List.finRange,List.map_ofFn,List.ofFn_add,List.map_append,List.sum_append,
    Function.comp_def,join_left,join_right,amt]

private theorem costs {n : Nat} {a b : Fin n → Bi} (h : ∀ i, amt (a i) ≤ 5 * amt (b i)) :
    mass a ≤ 5 * mass b := by
  unfold mass
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons i l ih =>
    have le := h i
    simp only [List.map_cons,List.sum_cons]
    omega

theorem stemSize (d : Nat) (T : Bi) : amt (stem C d T) = amt T + d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [FundingShapes.stem,unary,amt,GoucherSize.sizeGraft]
    unfold amt at *
    simp [List.finRange,List.ofFn_succ,ih]
    omega

private theorem clusterMass {n : Nat} (ks : Fin n → Nat) :
    amt (bundle ks) = amt (cluster ks) + n + 2 := by
  have plus (l : List (Fin n)) :
      (l.map (fun i => amt (line (ks i)))).sum =
        (l.map (fun i => amt (EChain.star (ks i)))).sum + l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have eq : amt (EChain.star (ks i)) = ks i + 1 := EChain.rawStar _
      have a : amt (line (ks i)) = ks i + 2 := EChain.stemSize _
      simp only [List.length_cons,List.map_cons,List.sum_cons,ih,a,eq]
      omega
  have c : amt (cluster ks) = 1 + mass (fun i => EChain.star (ks i)) :=
    GoucherSize.sizeGraft ..
  rw [bundle,arms,split,c,show mass extraArm = 2 from rfl]
  simp only [mass,plus,List.length_finRange]
  omega

private theorem enough {n : Nat} (ks : Fin n → Nat) : n+1 ≤ amt (cluster ks) := by
  have le (l : List (Fin n)) : l.length ≤ (l.map fun i => amt (EChain.star (ks i))).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have eq : amt (EChain.star (ks i)) = ks i + 1 := EChain.rawStar _
      simp only [List.length_cons,List.map_cons,List.sum_cons,eq]
      omega
  have c : amt (cluster ks) = 1 + mass (fun i => EChain.star (ks i)) := GoucherSize.sizeGraft ..
  have bound := le (List.finRange n)
  rw [List.length_finRange] at bound
  rw [c,mass]
  omega

theorem recordSize (t : Record) : amt t.code ≤ 5 * amt t.orig := by
  cases t with
  | plain T h =>
    have pos : 0 < T.nodes.length := List.length_pos_of_mem T.root
    rw [Record.code,Record.orig,clean,amt,GoucherSize.sizeGraft,amt]
    have one : (leaf B).nodes.length = 1 := rfl
    simp [List.finRange,List.ofFn_succ,cleanKids,one]
    omega
  | bare k =>
    have unit : amt (cluster (fun _ : Fin 1 => k)) = 1 + amt (EChain.star k) := by
      rw [cluster,amt,GoucherSize.sizeGraft]
      simp [List.finRange,List.ofFn_succ,amt]
    have star : amt (EChain.star k) = k+1 := EChain.rawStar _
    rw [Record.code,Record.orig,clusterMass,unit,star]
    omega
  | chain d p ks =>
    have le := enough ks
    rw [Record.code,Record.orig,stemSize,stemSize,clusterMass]
    omega

theorem mixedLength {n : Nat} (ts : Fin n → Record) (d : Nat) :
    (graft C (topKids ts d)).nodes.length =
      (graft C (topKids ts 0)).nodes.length + d := by
  have one : (leaf B).nodes.length = 1 := rfl
  change amt _ = amt _ + _
  rw [topKids,topKids,split,split]
  simp [mass,amt,one,List.map_const',Nat.add_assoc]

theorem mixedSize {n : Nat} (ts : Fin n → Record) (d : Nat) :
    (graft C (topKids ts d)).nodes.length ≤ 5 * (Plan.mixed ts).orig.nodes.length + d := by
  have one : (leaf B).nodes.length = 1 := rfl
  have h := costs (a:=fun i => (ts i).code) (b:=fun i => (ts i).orig)
    (fun i => recordSize (ts i))
  have raw : amt (Plan.mixed ts).orig = 1 + mass (fun i => (ts i).orig) :=
    GoucherSize.sizeGraft ..
  have unit : mass (fun _ : Fin (4+d) => leaf B) = 4+d := by
    simp [mass,amt,one,List.map_const']
  change amt _ ≤ 5 * amt _ + d
  rw [topKids,split,unit,raw]
  omega

theorem planSize (s : Plan) (d : Nat) :
    (s.code d).nodes.length ≤ 61 * s.orig.nodes.length + d := by
  cases s with
  | pure k =>
    have h : (EChain.star k).nodes.length = k+1 := EChain.rawStar _
    rw [Plan.code,Plan.orig,EJPrelude.markerSize,h]
    omega
  | mixed ts =>
    rw [Plan.code]
    have := mixedSize ts d
    omega

theorem planGrow (s : Plan) {d e : Nat} (lt : d < e) :
    (s.code d).nodes.length < (s.code e).nodes.length := by
  cases s with
  | pure k =>
    rw [Plan.code,Plan.code,EJPrelude.markerSize,EJPrelude.markerSize]
    omega
  | mixed ts =>
    rw [Plan.code,Plan.code,mixedLength ts d,mixedLength ts e]
    omega

#print axioms planSize
#print axioms planGrow
end TreeThree.ELOne
