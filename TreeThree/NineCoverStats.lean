import TreeThree.NineCoverDefs

/-! Small arms need only be recognized in one embedding direction.
The equality of total sizes will recover the reverse comparison. -/
namespace TreeThree.NineCover
open NativeBranches FundingShapes EJ
open Eight.Multi (greenClean)
open DModel (Obj raw)
open DPrelude (green)
open Small (E)
open T5 (frame arms)
open EightCover (two)

variable {X z : Bi} {n : Nat}

private theorem decompose (clean : Shift.Clean X) :
    ∃ u : Obj, Same (raw u) X ∧ (raw u).nodes.length = X.nodes.length := by
  have a : ¬ E OpeningHC.D.1 (real X) := by
    intro e
    apply clean.1.1
    apply (NativeBranches.exact ..).mpr
    apply ProfileTrees.law.trans _ e
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  have b : ¬ E OpeningHC.D.2 (real X) := by
    intro e
    apply clean.1.2.1
    apply (NativeBranches.exact ..).mpr
    apply ProfileTrees.law.trans _ e
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  obtain ⟨u,m,k,sz⟩ := DModel.general a b
  exact ⟨u,⟨(NativeBranches.exact ..).mpr k,(NativeBranches.exact ..).mpr m⟩,sz⟩

theorem blueEdge (blue : Has X) (clean : Shift.Clean X) (sz : 2 ≤ X.nodes.length) :
    Enters (unary B (leaf C)) X ∨ Enters (unary C (leaf B)) X := by
  obtain ⟨u,⟨e,f⟩,len⟩ := decompose clean
  cases u with
  | bare => change 1 = _ at len; omega
  | blue T free => exact .inl (into (Ladder.liftBlue (DModel.green free)) e)
  | @one m us =>
    have h : Has (graft C (fun i => raw (us i))) := into blue f
    obtain ⟨j,b⟩ := hasNode.mp h
    exact .inr (into (SevenArms.rise (xs:=fun i => raw (us i)) (i:=j) b) e)

private theorem node (clear : ¬ Has X) (sz : 2 ≤ X.nodes.length) :
    ∃ m, ∃ us : Fin (m+1) → Bi, Enters (graft C us) X ∧
      (∀ i, ¬ Has (us i)) ∧ (graft C us).nodes.length = X.nodes.length := by
  obtain ⟨u,⟨e,_⟩,len⟩ := decompose (greenClean clear)
  have no : ¬ Has (raw u) := fun h => clear (into h e)
  cases u with
  | bare => exact (no (EChain.self _)).elim
  | blue => exact (no (hasRoot _)).elim
  | @one m us =>
    cases m with
    | zero =>
      rw [raw,GoucherSize.sizeGraft] at len
      simp at len
      omega
    | succ m =>
      exact ⟨m,fun i => raw (us i),e,fun j b => no (into b
        (rootChild (a:=fun i => raw (us i)) j)),len⟩

theorem greenEdge (clear : ¬ Has X) (sz : 2 ≤ X.nodes.length) :
    Enters (green 1) X := by
  obtain ⟨m,us,e,free,_⟩ := node clear sz
  exact into (SevenArms.rise (xs:=us) (i:=0) (DModel.green (free _))) e

theorem greenThree (clear : ¬ Has X) (sz : 3 ≤ X.nodes.length) :
    Enters (green 2) X ∨ Enters T5.forkTop X := by
  obtain ⟨m,us,e,free,len⟩ := node clear (by omega)
  cases m with
  | zero =>
    rw [GoucherSize.sizeGraft] at len
    simp only [List.finRange,List.map_ofFn] at len
    simp only [List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil,Function.comp_apply,
      Nat.add_zero] at len
    exact .inl (into (SevenArms.rise (xs:=us) (i:=0) (greenEdge (free _) (by omega))) e)
  | succ m =>
    have le : 2 ≤ m+1+1 := by omega
    refine .inr (into ?_ e)
    apply (constructorLaw ..).mpr
    refine .inl ⟨rfl,Fin.castLE le,fun _ _ h => Fin.ext (congrArg (Fin.val (n:=m+1+1)) h),?_⟩
    intro i
    simp only [ite_self]
    exact DModel.green (free _)

theorem pos (x : Bi) : 1 ≤ x.nodes.length := List.length_pos_of_mem x.root

theorem weight (sz : z.nodes.length = 4) {ys : Fin n → Bi}
    (cost : (frame z ys).nodes.length = 9) :
    ((List.finRange n).map fun i => (ys i).nodes.length).sum = 4 := by
  rw [T5.frameSize sz] at cost
  omega

theorem sole (sz : z.nodes.length = 4) {ys : Fin 1 → Bi}
    (cost : (frame z ys).nodes.length = 9) : (ys 0).nodes.length = 4 := by
  have sum := weight sz cost
  simp [List.finRange,List.ofFn_succ] at sum
  exact sum

theorem pairMass (sz : z.nodes.length = 4) {ys : Fin 2 → Bi}
    (cost : (frame z ys).nodes.length = 9) :
    (ys 0).nodes.length + (ys 1).nodes.length = 4 := by
  have sum := weight sz cost
  simp only [List.finRange,List.map_ofFn] at sum
  simp only [List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil,Function.comp_apply,
    Nat.add_zero] at sum
  exact sum

theorem twoFit {ys : Fin 2 → Bi} {A D : Bi} (a : Enters A (ys 0)) (b : Enters D (ys 1))
    (z : Bi) : Enters (frame z (two A D)) (frame z ys) := by
  apply MixedOrder.frameEnter
  refine ⟨id,Function.injective_id,?_⟩
  intro i
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact a
  exact b

theorem twoSwap {ys : Fin 2 → Bi} {A D : Bi} (a : Enters A (ys 1)) (b : Enters D (ys 0))
    (z : Bi) : Enters (frame z (two A D)) (frame z ys) := by
  apply MixedOrder.frameEnter
  let f : Fin 2 → Fin 2 := fun i => if i=0 then 1 else 0
  refine ⟨f,by unfold f Function.Injective; decide,?_⟩
  intro i
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact a
  exact b

end TreeThree.NineCover
