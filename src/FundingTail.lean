import FundingShapes
import TerminalAssembly
import OpeningEquivalence

namespace FundingTail
open NativeBranches FundingShapes TreeResearch GlobalExchange

theorem pureOrder (s t : NativeBranches.Tree 1) :
    Enters (pureC s) (pureC t) ↔ Enters s t := by
  constructor <;> rintro ⟨e⟩
  · exact ⟨⟨e.f,e.valid,e.injective,fun _ => Subsingleton.elim _ _,e.infimum⟩⟩
  · exact ⟨⟨e.f,e.valid,e.injective,fun _ => rfl,e.infimum⟩⟩

theorem rootB (t : NativeBranches.Tree 1) : (wrap t).colour []=B := rfl

theorem noDive (s t : NativeBranches.Tree 1) : ¬Enters (wrap s) (pureC t) := by
  rintro ⟨e⟩
  have lab := e.label (u:=[]) (show At (wrap s) [] [] from (wrap s).root)
  have : C=B := lab
  contradiction

theorem wrapOrder (s t : NativeBranches.Tree 1) :
    Enters (wrap s) (wrap t) ↔ Enters s t := by
  change Enters (graft B (fun _ : Fin 1 => pureC s)) (graft B (fun _ : Fin 1 => pureC t)) ↔ _
  rw [constructorLaw]
  constructor
  · rintro (⟨_,f,_,sub⟩|⟨_,dive⟩)
    · exact (pureOrder s t).mp (sub 0)
    · exact (noDive s t dive).elim
  · intro e
    exact Or.inl ⟨rfl,id,fun _ _ eq => eq,fun _ => (pureOrder s t).mpr e⟩

def hasB (T : TreeResearch.Tree 2) := ∃ i, T.colour i=B
theorem markedRoot (t : NativeBranches.Tree 1) : hasB (real (wrap t)) := by
  let k := number (wrap t) [] (wrap t).root
  exact ⟨k,by change (wrap t).colour (address (wrap t) k)=B; rw [numberSpec]; rfl⟩

def source (x : ControlledTriple.Triple) := NativeComb.tree (ChartCore.spine x.1 [x.2.1,x.2.2])
noncomputable def item (x : ControlledTriple.Triple) := real (wrap (source x))

theorem mass (x : ControlledTriple.Triple) : (item x).n=1+(5+ControlledTriple.degree x) := by
  have mono := TerminalAssembly.cost x
  change (source x).nodes.length=5+ControlledTriple.degree x at mono
  change (wrap (source x)).nodes.length=_
  simp [wrap,unary,graft,childAddresses,List.finRange,List.ofFn_succ,pureC,mono,Nat.add_comm]

theorem reflects {x y : ControlledTriple.Triple} (h : Nonempty (Embedding (item x) (item y))) :
    ControlledTriple.below x y :=
  (TerminalAssembly.order _ _).mp ((exact ..).mp ((wrapOrder ..).mp ((exact ..).mpr h)))

private theorem shiftWrap {t : Nat} {xs : List ControlledTriple.Triple}
    (ok : ControlledTriple.Play 5 t xs) : TreeLegal (t+1) (xs.map item) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    have fits : 5+ControlledTriple.degree x≤t := ok.1
    refine ⟨by rw [mass]; omega,?_,ih ok.2.2⟩
    intro T ht e
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht
    exact ok.2.1 y hy (reflects e)

theorem history : ∃ xs : List (TreeResearch.Tree 2), TreeLegal 255 xs ∧
    255+xs.length=3+CombReplay.tower 250 ∧ ∀ T∈xs, ∃ x, T=item x := by
  obtain ⟨ys,ok,clock⟩ := ControlledTriple.candidate 5 249
  rw [show 249+1=250 by decide] at clock
  refine ⟨ys.map item,shiftWrap ok,by simp; omega,?_⟩
  intro T ht; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht; exact ⟨x,rfl⟩

noncomputable def W := 2+peak 2 hasB

/-- Any B-only prefix leaves the image of every one-colour history pristine:
an embedding out of any prefix move would have to place its B vertex. -/
theorem protect (A : TreeResearch.Tree 1 → Prop) :
    W + peak W A ≤ StandardTree.TREE 3+1 := by
  obtain ⟨⟨pre,good,all,len⟩,_⟩ := peakSpec 2 hasB
  obtain ⟨⟨ys,play,_,cert⟩,_⟩ := peakSpec W A
  let inc := OpeningEquivalence.includeTree B
  let tail := ys.map inc
  have legal : TreeLegal W tail := TreeResearch.transfer inc
    (fun e => (OpeningEquivalence.includeOrder B _ _).mp e) (fun _ => Nat.le_refl _) play
  have post : TreeLegal (2+pre.length) tail := by simpa [W,len] using legal
  have both := DecimalExchange.join good post (by
    intro S hs U hu
    obtain ⟨T,_,rfl⟩ := List.mem_map.mp hu
    rintro ⟨e⟩
    obtain ⟨j,b⟩ := all S hs
    exact DeleteIndex.miss B (T.colour (e.f j)) ((e.label j).trans b))
  have count := (peakSpec 2 (fun _ : TreeResearch.Tree 2 => True)).2 _ both (fun _ _ => trivial)
  rw [OpeningEquivalence.exactOpening 2]
  simp only [List.length_append,tail,List.length_map,len,cert] at count
  unfold W at *; omega

theorem peakMono {t u : Nat} (A : TreeResearch.Tree q → Prop) (le : t≤u) : peak t A≤peak u A := by
  obtain ⟨⟨xs,play,allowed,len⟩,_⟩ := peakSpec t A
  exact len ▸ (peakSpec u A).2 xs (TreeResearch.relax play le) allowed

/-- Even if w is chosen indirectly by equality of endpoints, it must be
at least W. This avoids treating the manuscript's two starting turns as equal. -/
theorem startDominates {w : Nat} (A : TreeResearch.Tree 1 → Prop)
    (front : StandardTree.TREE 3+1=w+peak w A) : W≤w := by
  have high := protect A
  apply Classical.byContradiction; intro small
  have := peakMono A (show w≤W by omega)
  omega
#print axioms history
#print axioms startDominates
end FundingTail
