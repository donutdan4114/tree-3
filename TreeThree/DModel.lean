import TreeThree.DLimit

/-! After D every zero is terminal or has exactly one entirely green
subtree. Keep those subtrees intact as native trees. -/
namespace TreeThree.DModel
open NativeBranches FundingShapes EJ
open OpeningAD (first second)
open EChain (tag)
open EJPrelude (blocker)
open Small (E hit)
open Opening (after)
open OpeningHC (D)

inductive Obj where
  | bare
  | blue (T : Bi) (h : ¬ Has T)
  | one {n : Nat} (xs : Fin n → Obj)

def raw : Obj → Bi
  | .bare => leaf B
  | .blue T _ => unary B T
  | .one xs => graft C (fun i => raw (xs i))

theorem clean (x : Obj) : ¬ Enters first (raw x) := by
  induction x with
  | bare => exact (limitedTag (k:=0) (by decide)).1
  | blue T h =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨_,_,_,q⟩|⟨_,dive⟩
    · exact h (q 0)
    exact (limitedGreen h).1 dive
  | one xs ih =>
    intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    exact ih i dive

open StandardTree NativeChildren
open BinaryNative (top whole)

private noncomputable def draw (p : Point 2) : Bi :=
  graft (p.tree.colour p.root) (fun i => draw (pointAt p ((branches p).get i)))
termination_by mass p
decreasing_by exact smaller _ _

private theorem rep (p : Point 2) : EChain.Represents p (draw p) := by
  rw [draw]
  exact EChain.nodeIso p _ rfl _ (fun _ => rep _)
termination_by mass p
decreasing_by exact smaller _ _

theorem green {T : Bi} (h : ¬ Has T) : Enters (leaf C) T := by
  have present : Enters (leaf (T.colour [])) T := by
    apply (NativeBranches.exact ..).mpr
    let i := number T [] T.root
    refine ⟨⟨fun _ => i,fun {_ _} _ => Subsingleton.elim (α:=Fin 1) _ _,?_,?_⟩⟩
    · intro j
      have e : j = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
      rw [e]
      change T.colour (address T (number T [] T.root)) = T.colour []
      rw [numberSpec]
    · intro _ _
      exact ((real T).idem _).symm
  rcases OpeningMark.bit (T.colour []) with b|c
  · rw [b] at present
    exact (h present).elim
  rw [c] at present
  exact present

private theorem zero {n : Nat} (a : Fin n → Bi) (h : ¬ Enters first (graft B a))
    (k : ¬ Enters second (graft B a)) : ∃ X : Obj, raw X = graft B a := by
  have free (i : Fin n) : ¬ Has (a i) := by
    intro cmp
    exact h ((constructorLaw ..).mpr (.inl ⟨rfl,fun _ => i,
      fun _ _ _ => Subsingleton.elim (α:=Fin 1) _ _,fun _ => cmp⟩))
  have few : n < 2 := by
    by_contra no
    have le : 2 ≤ n := by omega
    apply k
    apply (constructorLaw ..).mpr
    refine .inl ⟨rfl,Fin.castLE le,fun _ _ e => Fin.ext (congrArg (Fin.val (n:=n)) e),?_⟩
    intro i
    simp only [ite_self]
    exact green (free _)
  cases n with
  | zero =>
    refine ⟨.bare,?_⟩
    rw [raw,leaf]
    exact congrArg (graft B) (funext fun i => i.elim0)
  | succ n =>
    have eq : n=0 := by omega
    subst n
    refine ⟨.blue (a 0) (free 0),?_⟩
    rw [raw,unary]
    exact congrArg (graft B) (funext fun i => congrArg a (Subsingleton.elim (α:=Fin 1) _ _))

private theorem shape (p : Point 2) (a : ¬ Enters first (draw p))
    (b : ¬ Enters second (draw p)) : ∃ x, raw x = draw p := by
  rw [draw] at a b ⊢
  rcases OpeningMark.bit (p.tree.colour p.root) with c|c
  · rw [c] at a b ⊢
    exact zero _ a b
  rw [c] at a b ⊢
  let sub (i : Fin (branches p).length) := pointAt p ((branches p).get i)
  have each (i) : ∃ x, raw x = draw (sub i) :=
    shape (sub i)
      (fun e => a (into e (rootChild (a:=fun j => draw (sub j)) i)))
      (fun e => b (into e (rootChild (a:=fun j => draw (sub j)) i)))
  refine ⟨.one (fun i => (each i).choose),?_⟩
  rw [raw]
  exact congrArg (graft C) (funext fun i => (each i).choose_spec)
termination_by mass p
decreasing_by exact smaller _ _

/-- The same decomposition works after the final pure colour starts. -/
theorem general {T : Small.Bi} (a : ¬ E D.1 T) (b : ¬ E D.2 T) :
    ∃ x, E T (real (raw x)) ∧ E (real (raw x)) T ∧ (raw x).nodes.length = T.n := by
  have agree := rep (top T)
  have ok := whole.mp agree.1
  have back := whole.mp agree.2
  have forbid {p : Small.Bi} {U : Bi} (h : ¬ E p T) (e : E p (real U)) :
      ¬ Enters U (draw (top T)) := by
    intro m
    obtain ⟨f⟩ := e
    obtain ⟨g⟩ := (NativeBranches.exact ..).mp m
    obtain ⟨k⟩ := back
    exact h ⟨k.comp (g.comp f)⟩
  obtain ⟨x,h⟩ := shape (top T)
    (forbid a (by rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)))
    (forbid b (by rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)))
  exact ⟨x,by rw [h]; exact ok,by rw [h]; exact back,
    by rw [h,EChain.repMass agree,full]⟩

private theorem existsView {T : Small.Bi} (h : after hit D T) : ∃ x, raw x = draw (top T) := by
  have toD : after hit D (real (draw (top T))) := by
    obtain ⟨f⟩ := whole.mp (rep (top T)).1
    obtain ⟨g⟩ := whole.mp (rep (top T)).2
    refine ⟨fun bad => h.1 (fun i => (f.label i).symm.trans (bad _)),?_,?_⟩
    · rintro ⟨k⟩; exact h.2.1 ⟨g.comp k⟩
    rintro ⟨k⟩; exact h.2.2 ⟨g.comp k⟩
  obtain ⟨_,a,b⟩ := (EJPrelude.after_iff _).mp toD
  exact shape _ a b

noncomputable def view (T : Small.Bi) : Obj := by
  classical
  exact if h : after hit D T then (existsView h).choose else .bare

private theorem selected {T : Small.Bi} (h : after hit D T) : raw (view T) = draw (top T) := by
  rw [view,dif_pos h]
  exact (existsView h).choose_spec

theorem original {T : Small.Bi} (h : after hit D T) :
    E T (real (raw (view T))) ∧ E (real (raw (view T))) T := by
  rw [selected h]
  exact ⟨whole.mp (rep _).1,whole.mp (rep _).2⟩

theorem size {T : Small.Bi} (h : after hit D T) : (raw (view T)).nodes.length = T.n := by
  rw [selected h,EChain.repMass (rep _),full]

theorem mark {T : Small.Bi} (h : after hit D T) : Has (raw (view T)) := by
  obtain ⟨i,blue⟩ := OpeningMark.zeroExists h.1
  obtain ⟨f⟩ := (original h).1
  apply (NativeBranches.exact ..).mpr
  refine ⟨⟨fun _ => f.f i,fun {_ _} _ => Subsingleton.elim (α:=Fin 1) _ _,?_,?_⟩⟩
  · intro x
    have eq : x = (0 : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    rw [eq]
    exact (f.label i).trans blue
  · intro x y
    exact ((real (raw (view T))).idem _).symm

#print axioms original
#print axioms mark
#print axioms size
end TreeThree.DModel
