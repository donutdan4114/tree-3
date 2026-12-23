import TreeThree.OpeningADCode

/-! Every frame avoids the seven fixed patterns. The last five of
these patterns form a legal start for opening D on turns four to eight. -/
namespace TreeThree.OpeningAD
open TreeResearch NativeBranches FundingShapes GoucherShape GoucherReflect
open Small (hit E)
open OpeningHC (D)
open Opening (after)
open NativeComb (Mono)

private theorem noPatternArm {n : Nat} {k : Fin n → Bi} (mem : graft B k ∈ pre) (s : Centre) (i : Fin s.n) :
    ¬ Enters (graft B k) (arm s i) := by
  intro cmp
  rw [arm] at cmp
  split at cmp
  · apply GoucherPre.avoidBody (a:=1) (b:=0) (X:=NativeComb.leaf) mem
    exact (constructorLaw ..).mpr (.inr ⟨0,cmp⟩)
  split at cmp
  · apply GoucherPre.avoidBody (a:=0) (b:=1) (X:=NativeComb.leaf) mem
    exact (constructorLaw ..).mpr (.inr ⟨0,cmp⟩)
  · exact GoucherPre.avoidBody (a:=0) (b:=0) (X:=s.xs.get ⟨i.val-s.k,by
      have := i.isLt; unfold Centre.n at *; omega⟩) mem
      ((constructorLaw ..).mpr (.inr ⟨0,cmp⟩))

private theorem noStemArm (n : Nat) (s : Centre) (i : Fin s.n) :
    ¬Enters (stem C (n+1) (leaf B)) (arm s i) := by
  have tag (m : Nat) : ∃ u, At (stem C m (leaf B)) [] u ∧
      (stem C m (leaf B)).colour u = B := by
    induction m with
    | zero => exact ⟨[],(leaf B).root,rfl⟩
    | succ m ih =>
      obtain ⟨u,h,c⟩ := ih
      let k (_ : Fin 1) := stem C m (leaf B)
      rw [FundingShapes.stem]
      exact ⟨[(0 : Fin 1).val]++u,(atArm C k 0 u).mpr h, (labelArm C k 0 u).trans c⟩
  rw [arm]
  split
  · rw [FundingShapes.stem]
    intro e
    rcases (constructorLaw ..).mp e with ⟨eq,_⟩|⟨_,h⟩
    · contradiction
    exact noLeaf (Nat.succ_pos _) h
  split
  · rw [FundingShapes.stem]
    exact noLeaf (Nat.succ_pos _)
  exact noGreen (tag (n+1)) _

private theorem noStemCentre (n : Nat) (s : Centre) :
    ¬ Enters (stem C (n+2) (leaf B)) (centre s) := by
  intro e
  rw [FundingShapes.stem] at e
  rcases (constructorLaw ..).mp e with ⟨_,f,_,hit⟩|⟨i,dive⟩
  · exact noStemArm n s (f 0) (hit 0)
  · exact noStemArm (n+1) s i dive

private theorem form {S : Bi} (h : S ∈ pre) :
    (∃ n, ∃ k : Fin n → Bi, S = graft B k) ∨ S = stem C 3 (leaf B) := by
  simp only [pre,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl ⟨1,_,rfl⟩
  · exact .inl ⟨2,_,rfl⟩
  · exact .inl ⟨1,_,rfl⟩
  · exact .inl ⟨1,_,rfl⟩
  · exact .inl ⟨1,_,rfl⟩
  · exact .inl ⟨1,_,rfl⟩
  · exact .inr rfl

private theorem noPatternCentre {S : Bi} (h : S ∈ pre) (s : Centre) : ¬ Enters S (centre s) := by
  rcases form h with ⟨n,k,rfl⟩|rfl
  · intro e
    rcases (constructorLaw ..).mp e with ⟨eq,_⟩|⟨i,dive⟩
    · contradiction
    exact noPatternArm h s i dive
  exact noStemCentre 1 s

theorem noPattern {S : Bi} (h : S ∈ pre) (L : List Centre) : ¬ Enters S (frame L) := by
  rcases form h with ⟨n,k,rfl⟩|rfl
  · intro e
    rcases (constructorLaw ..).mp e with ⟨eq,_⟩|⟨i,dive⟩
    · contradiction
    exact noPatternCentre h _ dive
  intro e
  rw [FundingShapes.stem] at e
  rcases (constructorLaw ..).mp e with ⟨_,f,_,into⟩|⟨_,dive⟩
  · exact noStemCentre 0 _ (into 0)
  exact noPatternCentre h _ dive

def first := unary B (leaf B)
def second := fork B (leaf C) (leaf C)
def start := pre.drop 2
theorem initial : pre = first :: second :: start := rfl

private theorem initialEdge : E (real first) D.1 := by
  rw [←Patterns.realize_eq]
  exact Alphabet.fits_iff.mp (by decide +kernel)

private theorem initialFan : E (real second) D.2 := by
  rw [←Patterns.realize_eq]
  exact Alphabet.fits_iff.mp (by decide +kernel)

theorem accepts (L : List Centre) (pos : 0 < L.length) : after hit D (real (frame L)) := by
  refine ⟨?_,?_,?_⟩
  · let i : Fin L.length := ⟨0,pos⟩
    obtain ⟨u,h,c⟩ := tagged (L.get i)
    have blue : FundingTail.hasB (real (centre (L.get i))) := by
      refine ⟨number _ u h,?_⟩
      change (centre (L.get i)).colour (address _ (number _ u h)) = B
      rw [numberSpec,c]
    obtain ⟨j,hj⟩ := GoucherSize.viaChild C (fun k => centre (L.get k)) i blue
    intro all
    have eq : B = 1 := hj.symm.trans (all j)
    contradiction
  · rintro ⟨f⟩
    obtain ⟨g⟩ := initialEdge
    exact noPattern (S:=first) (.head _) L ((NativeBranches.exact ..).mpr ⟨f.comp g⟩)
  · rintro ⟨f⟩
    obtain ⟨g⟩ := initialFan
    exact noPattern (S:=second) (.tail _ (.head _)) L ((NativeBranches.exact ..).mpr ⟨f.comp g⟩)

theorem startLegal : TreeLegal 4 (start.map real) ∧
    ∀ S ∈ start.map real, after hit D S := by
  have legal := GoucherPre.initial
  rw [initial,List.map_cons,List.map_cons] at legal
  refine ⟨legal.2.2.2.2,?_⟩
  intro S h
  refine ⟨?_,?_,?_⟩
  · obtain ⟨T,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,c⟩ := GoucherPre.containsB (T:=T) (by rw [initial]; exact .tail _ (.tail _ ht))
    intro all
    have bad : B = 1 := c.symm.trans (all i)
    contradiction
  · obtain ⟨g⟩ := initialEdge
    rintro ⟨f⟩
    exact legal.2.1 _ (.tail _ h) ⟨f.comp g⟩
  · obtain ⟨g⟩ := initialFan
    rintro ⟨f⟩
    exact legal.2.2.2.1 _ h ⟨f.comp g⟩

#print axioms noPattern
#print axioms accepts
#print axioms startLegal
end TreeThree.OpeningAD
