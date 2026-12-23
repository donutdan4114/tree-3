import TreeThree.EChainCore

/-! Every eligible E subtree is a tree of ones with zero stars.
The representation here preserves the entire meet tree in both directions. -/
namespace TreeThree.EChain
open StandardTree NativeChildren
open NativeBranches (graft real Enters)
open FundingShapes (B C leaf unary)
open BinaryNative (top whole)
open NativeGraft (assign comp child childMaps childInj rootAddress)
open Small Opening OpeningHC

def Pure (T : Bi) := T.colour (NativeAddresses.root T) = 0

noncomputable def view (p : Point 2) : Obj :=
  if p.tree.colour p.root = 0 then .zero (mass p - 1)
  else .one (fun i : Fin (branches p).length => view (pointAt p ((branches p).get i)))
termination_by mass p
decreasing_by exact smaller _ _

noncomputable def code (b : Bool) (d : Nat) (T : Bi) : Bi :=
  real (encode b d (view (top T)))

theorem pureView {T : Bi} (h : Pure T) : view (top T) = .zero (T.n-1) := by
  change (top T).tree.colour (top T).root = 0 at h
  rw [view,if_pos h,full]

theorem pureChain {T : Bi} (h : Pure T) (b : Bool) (d : Nat) :
    code b d T = real (tag (lengthen b d (T.n-1))) := by
  rw [code,pureView h,encode]

theorem viewColour (T : Bi) : (raw (view (top T))).colour [] = B ↔ Pure T := by
  by_cases h : Pure T
  · rw [pureView h]; exact iff_of_true rfl h
  change ¬ (top T).tree.colour (top T).root = 0 at h
  rw [view,if_neg h]
  exact iff_of_false (by change ¬ C = B; decide) h

def Represents (p : Point 2) (X : FundingShapes.Bi) :=
  Below p (top (real X)) ∧ Below (top (real X)) p

theorem nodeIso (p : Point 2) (a : Fin 2) (lab : p.tree.colour p.root = a)
    (kids : Fin (branches p).length → FundingShapes.Bi)
    (ok : ∀ i, Represents (pointAt p ((branches p).get i)) (kids i)) :
    Represents p (graft a kids) := by
  constructor
  · apply glue (g:=fun i => child a kids (index p i))
    · change p.tree.colour p.root =
        (graft a kids).colour (NativeBranches.address _ (top (real (graft a kids))).root)
      rw [rootAddress]
      exact lab
    · intro i j e
      exact (getIndex p i).symm.trans
        ((congrArg (branches p).get (childInj _ _ e)).trans (getIndex p j))
    · intro i
      have left := (ok (index p i)).1
      rw [getIndex] at left
      exact comp left (childMaps a kids _).1
  apply assign lab.symm (branches p).get
  · exact fun _ _ => getInj (branchesNodup _)
  exact fun i => (ok i).2

private theorem leafIso (p : Point 2) (a : Fin 2) (lab : p.tree.colour p.root = a)
    (no : Branch p → False) : Represents p (leaf a) := by
  constructor
  · apply glue (g:=fun i => False.elim (no i))
    · change p.tree.colour p.root =
        (leaf a).colour (NativeBranches.address _ (top (real (leaf a))).root)
      rw [rootAddress]
      exact lab
    · exact fun i => (no i).elim
    exact fun i => (no i).elim
  exact assign lab.symm Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)

theorem repMass {p : Point 2} {X : FundingShapes.Bi} (h : Represents p X) :
    X.nodes.length = mass p := by
  have a := NativeChartExtraction.massMono h.1
  have b := NativeChartExtraction.massMono h.2
  rw [full] at a b
  exact Nat.le_antisymm b a

theorem blueLeaf {p : Point 2} (ok : after hit E₀ p.tree) (lab : p.tree.colour p.root = B)
    (i : Branch p) : Represents (pointAt p i) (leaf B) := by
  have blue : p.tree.colour i.val = B := by
    apply (OpeningMark.bit _).resolve_right
    intro g
    exact ok.2.1 (edge_iff.mpr ⟨_,_,lab,g,i.property.1,i.property.2.1⟩)
  apply leafIso _ _ blue
  intro j
  rcases OpeningMark.bit (p.tree.colour j.val) with b|g
  · exact ok.2.2 (path_iff.mpr ⟨_,_,_,lab,blue,b,⟨i.property.1,i.property.2.1⟩,
      j.property.1,j.property.2.1⟩)
  exact ok.2.1 (edge_iff.mpr ⟨_,_,blue,g,j.property.1,j.property.2.1⟩)

theorem represents (p : Point 2) (ok : after hit E₀ p.tree) : Represents p (raw (view p)) := by
  rw [view]
  split
  · rename_i h
    have count : mass p - 1 = (branches p).length := by
      have cost (i : Branch p) : mass (pointAt p i) = 1 := (repMass (blueLeaf ok h i)).symm
      rw [NativeChildren.split p]
      simp [cost,List.map_const']
    rw [count,raw,star]
    exact nodeIso p B h _ (fun i => blueLeaf ok h _)
  · rename_i h
    rw [raw]
    exact nodeIso p C ((OpeningMark.bit _).resolve_left h) _
      (fun _ => represents _ ok)
termination_by mass p
decreasing_by exact smaller _ _

theorem original {T : Bi} (ok : after hit E₀ T) :
    E T (real (raw (view (top T)))) ∧ E (real (raw (view (top T)))) T :=
  ⟨whole.mp (represents _ ok).1,whole.mp (represents _ ok).2⟩

theorem rawSize {T : Bi} (ok : after hit E₀ T) : (raw (view (top T))).nodes.length = T.n :=
  (repMass (represents _ ok)).trans (full T)

private theorem push {S T U : Bi} (a : E S T) (b : E T U) : E S U := by
  obtain ⟨f⟩ := a
  obtain ⟨g⟩ := b
  exact ⟨g.comp f⟩

theorem reflection {S T : Bi} {b c : Bool} {d e : Nat}
    (hs : after hit E₀ S) (ht : after hit E₀ T) (allow : c = true → Pure T → b = true)
    (he : e ≤ 2) (cmp : E (code b d S) (code c e T)) : E S T := by
  apply push (original hs).1
  refine push ?_ (original ht).2
  apply (NativeBranches.exact ..).mp
  exact reflect (fun hc ht => allow hc ((viewColour _).mp ht)) he
    ((NativeBranches.exact ..).mpr cmp)

theorem pattern {X Q T : Bi} {a : Obj} {b : Bool} {d : Nat}
    (hx : E X (real (raw a))) (hq : E (real (encode false 0 a)) Q)
    (ht : after hit E₀ T) (allow : b = true → ¬ Pure T) (hd : d ≤ 2)
    (cmp : E Q (code b d T)) : E X T := by
  apply push hx
  refine push ?_ (original ht).2
  apply (NativeBranches.exact ..).mp
  exact reflect (fun hb hh => (allow hb ((viewColour _).mp hh)).elim) hd
    ((NativeBranches.exact ..).mpr (push hq cmp))

private theorem stemMono {m n : Nat} (le : m ≤ n) :
    Enters (FundingShapes.stem C m (leaf C)) (FundingShapes.stem C n (leaf C)) := by
  induction le with
  | refl => exact self _
  | @step j _ ih =>
    cases m <;> exact (NativeBranches.constructorLaw ..).mpr (.inr ⟨0,ih⟩)

theorem tagMono {m n : Nat} (le : m ≤ n) : Enters (tag m) (tag n) := by
  cases m with
  | zero =>
    cases n <;> exact (NativeBranches.constructorLaw ..).mpr (.inl
      ⟨rfl,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩)
  | succ m =>
    cases n with
    | zero => omega
    | succ n =>
      exact (NativeBranches.constructorLaw ..).mpr (.inl
        ⟨rfl,id,fun _ _ h => h,fun _ => stemMono (by omega)⟩)

private theorem noMixedStem (k : Nat) :
    ¬ Enters (unary C (leaf B)) (FundingShapes.stem C k (leaf C)) := by
  induction k with
  | zero =>
    intro cmp
    obtain ⟨i,_⟩ := NativeBranches.forcedDive _ _ _ _ (by decide : 0 < 1) cmp
    exact i.elim0
  | succ k ih =>
    intro cmp
    rcases (NativeBranches.constructorLaw ..).mp cmp with ⟨_,_,_,hit⟩|⟨_,dive⟩
    · exact blue_not_stem Fin.elim0 k (hit 0)
    exact ih dive

theorem mixedPattern {Q T : Bi} {b : Bool} {d : Nat}
    (hq : E (edge 1 0) Q) (hp : Pure T) : ¬ E Q (code b d T) := by
  have edgeEq : E (real (unary C (leaf B))) (edge 1 0) := by
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  rw [pureChain hp]
  intro e
  have cmp := (NativeBranches.exact ..).mpr (push edgeEq (push hq e))
  cases h : lengthen b d (T.n-1) with
  | zero =>
    rw [h] at cmp
    rcases (NativeBranches.constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨j,_⟩
    · contradiction
    exact j.elim0
  | succ k =>
    rw [h] at cmp
    rcases (NativeBranches.constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨_,dive⟩
    · contradiction
    exact noMixedStem k dive

end TreeThree.EChain
