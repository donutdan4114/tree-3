import TreeThree.EightGreen

/-! Adjoin a leaf at the root of a pure tree. Cancellation recovers
the old order, and a path can only contain a code for a singleton. -/
namespace TreeThree.EightChain
open NativeBranches FundingShapes EJ
open Small (E)
open DModel (raw)
open T5 (frame arms)

variable {A D : Bi}

private theorem existsRoot (clear : ¬ Has A) :
    ∃ n, ∃ xs : Fin n → Bi, Same A (graft C xs) := by
  have g := DModel.limitedGreen clear
  have a : ¬ E OpeningHC.D.1 (real A) := by
    intro e
    apply g.1
    apply (NativeBranches.exact ..).mpr
    apply ProfileTrees.law.trans _ e
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  have b : ¬ E OpeningHC.D.2 (real A) := by
    intro e
    apply g.2.1
    apply (NativeBranches.exact ..).mpr
    apply ProfileTrees.law.trans _ e
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  obtain ⟨u,m,k,_⟩ := DModel.general a b
  have fromX := (NativeBranches.exact ..).mpr m
  have toX := (NativeBranches.exact ..).mpr k
  have no : ¬ Has (raw u) := fun e => clear (into e toX)
  cases u with
  | bare => exact (no (EChain.self _)).elim
  | blue => exact (no (hasRoot _)).elim
  | @one r ys =>
    exact ⟨r,fun i => raw (ys i),fromX,toX⟩

noncomputable def plus (A : Bi) : Bi := by
  classical
  exact if c : ¬ Has A then frame (leaf C) (existsRoot c).choose_spec.choose else A

private theorem give (c : ¬ Has A) :
    ∃ n, ∃ xs : Fin n → Bi, Same A (graft C xs) ∧ plus A = frame (leaf C) xs := by
  rw [plus,dif_pos c]
  exact ⟨_,_,(existsRoot c).choose_spec.choose_spec,rfl⟩

theorem plusSize (c : ¬ Has A) : (plus A).nodes.length = A.nodes.length + 1 := by
  obtain ⟨n,xs,⟨f,g⟩,eq⟩ := give c
  have sz := Nat.le_antisymm (EChain.mono f) (EChain.mono g)
  rw [eq,sz,T5.frame,GoucherSize.sizeGraft,GoucherSize.sizeGraft]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,T5.main,Function.comp_def,T5.slot,List.sum_cons,
    show (leaf C).nodes.length = 1 from rfl]
  omega

theorem plusClear (c : ¬ Has A) : ¬ Has (plus A) := by
  obtain ⟨_,xs,⟨_,g⟩,eq⟩ := give c
  rw [eq]
  intro e
  obtain ⟨i,b⟩ := EJ.hasNode.mp e
  cases i using Fin.cases with
  | zero => exact Eight.green b
  | succ i => exact c (into b (into (rootChild (a:=xs) i) g))

private theorem sub {n : Nat} (xs : Fin n → Bi) :
    Enters (graft C xs) (frame (leaf C) xs) :=
  (constructorLaw ..).mpr (.inl ⟨rfl,Fin.succ,fun _ _ e => Fin.succ_inj.mp e,
    fun _ => EChain.self _⟩)

theorem plusSub (c : ¬ Has A) : Enters A (plus A) := by
  obtain ⟨_,xs,⟨f,_⟩,eq⟩ := give c
  rw [eq]
  exact into f (sub xs)

theorem plusReflect (c : ¬ Has A) (d : ¬ Has D) (e : Enters (plus A) (plus D)) :
    Enters A D := by
  obtain ⟨_,xs,⟨f,_⟩,eq⟩ := give c
  obtain ⟨_,ys,⟨_,g⟩,eq'⟩ := give d
  rw [eq,eq'] at e
  rcases (constructorLaw ..).mp e with ⟨_,p,inj,h⟩|⟨i,dive⟩
  · obtain ⟨q,iq,j⟩ := MixedOrder.cancel (z:=leaf C) (xs:=xs) (ys:=ys)
      ⟨p,fun {_ _} => inj _ _,h⟩
    exact into f (into ((constructorLaw ..).mpr (.inl ⟨rfl,q,fun _ _ e => iq e,j⟩)) g)
  cases i using Fin.cases with
  | zero => exact into f (into (sub xs) (into dive (DModel.green d)))
  | succ i => exact into f (into (sub xs) (into dive (into (rootChild (a:=ys) i) g)))

theorem plusStem (c : ¬ Has A) (k : Nat) (e : Enters (plus A) (stem C k (leaf C))) :
    Enters A (leaf C) := by
  obtain ⟨n,xs,⟨f,_⟩,eq⟩ := give c
  rw [eq] at e
  cases n with
  | zero => exact into f ((constructorLaw ..).mpr
      (.inl ⟨rfl,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩))
  | succ n => exact (EJPrelude.noStem (by omega : 1 < n+1+1) k e).elim

end TreeThree.EightChain
