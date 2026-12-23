import TreeThree.DSibPlan

/-! The local records cost at most nine times the size of a child.
The outer records have room for the cluster, both types of markers,
and the green prefix before the payload. -/
namespace TreeThree.DSib
open NativeBranches FundingShapes EJ
open EChain (amt)

private def weight {n : Nat} (xs : Fin n → Bi) :=
  ((List.finRange n).map (fun i => amt (xs i))).sum

private theorem nodeSize {n : Nat} (xs : Fin n → Bi) :
    amt (graft C xs) = 1 + weight xs := GoucherSize.sizeGraft ..

private theorem unarySize (c : Fin 2) (T : Bi) : amt (unary c T) = 1 + amt T := by
  rw [amt,unary,GoucherSize.sizeGraft]
  simp [List.finRange,List.ofFn_succ,amt]

private theorem split {m n : Nat} (a : Fin m → Bi) (b : Fin n → Bi) :
    weight (EJ.join a b) = weight a + weight b := by
  simp only [weight,List.finRange,List.map_ofFn,List.ofFn_add,List.map_append,List.sum_append,
    Function.comp_def,join_left,join_right]

private theorem costs {n : Nat} {a b : Fin n → Bi} {k : Nat}
    (h : ∀ i, amt (a i) ≤ k * amt (b i)) : weight a ≤ k * weight b := by
  unfold weight
  generalize List.finRange n = l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h i) ih

private theorem positive (T : Bi) : 0 < amt T := List.length_pos_of_mem T.root

private theorem two {n : Nat} {xs : Fin n → Bi} (i : Fin n) : 2 ≤ amt (graft C xs) := by
  have e := EChain.mono (deeper (xs:=xs) (i:=i) (EChain.self _))
  have le : amt (unary C (xs i)) ≤ amt (graft C xs) := e
  rw [unarySize] at le
  have := positive (xs i)
  omega

theorem Item.cost {x y : Bi} (h : Item x y) : amt y ≤ 9 * amt x := by
  cases h with
  | plain _ _ =>
    have := positive x
    have le := stampSize 0 2 0 x
    omega
  | @marked T clear =>
    have le := stampSize 0 2 1 T
    rw [unarySize]
    omega

theorem Track.cost {x y : Bi} (h : Track x y) : 2 ≤ amt x ∧ amt y ≤ 9 * amt x := by
  induction h with
  | @bottom n xs ys pos items =>
    refine ⟨two ⟨0,pos⟩,?_⟩
    have le := costs (a:=ys) (b:=xs) (k:=9) (fun i => (items i).cost)
    rw [nodeSize,nodeSize,anchored,split,show weight (fun _ : Fin 1 => V) = 2 from rfl]
    omega
  | @step n xs ys i side _ ih =>
    refine ⟨two i,?_⟩
    have le : weight ys ≤ 9 * weight xs := by
      apply costs
      intro j
      by_cases eq : j=i
      · subst j; exact ih.2
      rw [(side j eq).1]
      omega
    rw [nodeSize,nodeSize]
    omega

theorem Part.cost (r : Part) : 1 + amt r.code ≤ 22 * amt r.orig := by
  cases r with
  | blank =>
    have le := stampSize 1 4 0 (leaf C)
    rw [Part.code,Part.kind,Part.payload,Part.orig]
    rw [show amt (leaf C) = 1 from rfl] at le
    rw [show amt (leaf B) = 1 from rfl]
    omega
  | solid T _ =>
    have le := stampSize 1 4 0 (unary C T)
    rw [unarySize] at le
    rw [Part.code,Part.kind,Part.payload,Part.orig,unarySize]
    omega
  | ordinary T _ _ =>
    have le := stampSize 1 4 1 T
    have := positive T
    rw [Part.code,Part.kind,Part.payload,Part.orig]
    omega
  | direct T _ =>
    have le := stampSize 1 4 2 T
    have := positive T
    rw [Part.code,Part.kind,Part.payload,Part.orig,unarySize]
    omega
  | branch X Y h =>
    have le := stampSize 1 4 3 Y
    have := h.cost
    rw [Part.code,Part.kind,Part.payload,Part.orig]
    omega

private theorem whole (r : Plan) (d : Nat) :
    amt (r.code d) = 1 + (weight (fun i => (r.parts i).code) + d) := by
  have unit : weight (fun _ : Fin d => leaf B) = d := by
    simp [weight,show amt (leaf B) = 1 from rfl,List.map_const']
  rw [Plan.code,nodeSize,Plan.arms,split,unit]

theorem Plan.cost (r : Plan) (d : Nat) : amt (r.code d) ≤ 22 * amt r.orig + d := by
  rw [whole]
  cases r with
  | single p pure =>
    have eq : weight (fun i => ((Plan.single p pure).parts i).code) = amt p.code := by
      change weight (fun _ : Fin 1 => p.code) = _
      simp [weight,List.finRange,List.ofFn_succ]
    rw [eq,orig]
    have := p.cost
    omega
  | @mixed n xs pos ok =>
    have le : weight (fun i => (xs i).code) ≤ 22 * weight (fun i => (xs i).orig) := by
      apply costs
      intro i
      have := (xs i).cost
      omega
    rw [orig,nodeSize]
    change 1 + (weight (fun i => (xs i).code) + d) ≤ _
    omega

theorem Plan.grow (r : Plan) {d e : Nat} (h : d < e) :
    amt (r.code d) < amt (r.code e) := by rw [whole,whole]; omega

#print axioms Plan.cost
#print axioms Plan.grow
end TreeThree.DSib
