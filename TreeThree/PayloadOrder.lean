import TreeThree.DModel

/-! For either remaining fourth move, the green payload of a
nonterminal zero is determined up to isomorphism by its size.
Excluding F leaves unary paths, excluding L leaves stars. -/
namespace TreeThree.PayloadOrder
open NativeBranches FundingShapes EJ
open StandardTree NativeChildren
open BinaryNative (top whole)
open Small (E)
open DGoal (F L)

private inductive Green : Bi → Prop where
  | node {n : Nat} {xs : Fin n → Bi} (children : ∀ i, Green (xs i)) : Green (graft C xs)

/-- Renumber the children at each point to obtain an induction
principle over grafts, even when the original addresses have gaps. -/
private noncomputable def draw (p : Point 2) : Bi :=
  graft (p.tree.colour p.root) (fun i => draw (pointAt p ((branches p).get i)))
termination_by mass p
decreasing_by exact smaller _ _

private theorem represents (p : Point 2) : EChain.Represents p (draw p) := by
  rw [draw]
  exact EChain.nodeIso p _ rfl _ (fun i => represents _)
termination_by mass p
decreasing_by exact smaller _ _

private theorem green (p : Point 2) (no : ¬ Has (draw p)) : Green (draw p) := by
  rw [draw] at no ⊢
  rcases OpeningMark.bit (p.tree.colour p.root) with b|c
  · rw [b] at no
    exact (no (hasRoot _)).elim
  rw [c] at no ⊢
  exact .node (fun i => green _ (fun e => no (hasNode.mpr ⟨i,e⟩)))
termination_by mass p
decreasing_by exact smaller _ _

private theorem rebuild {T : Bi} (no : ¬ Has T) : ∃ t, Same T t ∧ Green t := by
  let p := top (real T)
  obtain ⟨a,b⟩ := represents p
  have h : Same T (draw p) := ⟨(NativeBranches.exact ..).mpr (whole.mp a),
    (NativeBranches.exact ..).mpr (whole.mp b)⟩
  exact ⟨_,h,green p (fun y => no (into y h.2))⟩

private theorem root {X : Bi} (g : Green X) : Enters (leaf C) X := by
  cases g
  exact (constructorLaw ..).mpr (.inl ⟨rfl,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩)

private def split := fork C (leaf C) (leaf C)
private def path := unary C (unary C (leaf C))
private def chain (n : Nat) := stem C n (leaf C)
private def star (n : Nat) := graft C (fun _ : Fin n => leaf C)

private theorem chainForm {X : Bi} (g : Green X) (a : ¬ Enters split X) :
    ∃ n, X = chain n := by
  induction g with
  | @node n xs green ih =>
    have bound : n < 2 := by
      by_contra bad
      have le : 2 ≤ n := by omega
      apply a
      apply (constructorLaw ..).mpr
      refine .inl ⟨rfl,Fin.castLE le,fun _ _ e => Fin.ext (congrArg (Fin.val (n:=n)) e),?_⟩
      intro i
      simp only [ite_self]
      exact root (green _)
    cases n with
    | zero =>
      exact ⟨0,congrArg (graft C) (show xs = Fin.elim0 from funext fun i => i.elim0)⟩
    | succ n =>
      have h : n=0 := by omega
      subst n
      obtain ⟨k,hk⟩ := ih 0 (fun e => a (into e (rootChild 0)))
      refine ⟨k+1,?_⟩
      rw [chain,FundingShapes.stem,unary]
      exact congrArg (graft C) (funext fun i => (congrArg xs (Subsingleton.elim (α:=Fin 1) i 0)).trans hk)

private theorem leafForm {X : Bi} (g : Green X) (a : ¬ Enters (unary C (leaf C)) X) :
    X = leaf C := by
  cases g with
  | @node n xs green =>
    have eq : n = 0 := by
      by_contra ne
      let i : Fin n := ⟨0,by omega⟩
      exact a ((constructorLaw ..).mpr (.inl ⟨rfl,fun _ => i,
        fun _ _ _ => Subsingleton.elim (α:=Fin 1) _ _,fun _ => root (green i)⟩))
    subst n
    exact congrArg (graft C) (show xs = Fin.elim0 from funext fun i => i.elim0)

private theorem starForm {X : Bi} (g : Green X) (a : ¬ Enters path X) :
    ∃ n, X = star n := by
  cases g with
  | @node n xs green =>
    refine ⟨n,congrArg (graft C) (funext fun i => leafForm (green i) ?_)⟩
    intro h
    exact a ((constructorLaw ..).mpr (.inl ⟨rfl,fun _ => i,
      fun _ _ _ => Subsingleton.elim (α:=Fin 1) _ _,fun _ => h⟩))

private theorem noBelow {p : Small.Bi} {X T R : Bi}
    (a : ¬ E p (real (unary B X))) (hit : E p (real (unary B R))) (back : Enters T X) :
    ¬ Enters R T := by
  intro e
  have sub : Enters (unary B R) (unary B X) :=
    (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ h => h,fun _ => into e back⟩)
  obtain ⟨f⟩ := hit
  obtain ⟨g⟩ := (NativeBranches.exact ..).mp sub
  exact a ⟨g.comp f⟩

private theorem chainOrder {n m : Nat} (le : n ≤ m) : Enters (chain n) (chain m) := by
  induction le with
  | refl => exact EChain.self _
  | @step k _ ih =>
    exact into ih (rootChild (a:=fun _ : Fin 1 => chain k) 0)

private theorem starOrder {n m : Nat} (le : n ≤ m) : Enters (star n) (star m) :=
  (constructorLaw ..).mpr (.inl ⟨rfl,Fin.castLE le,
    fun _ _ h => Fin.ext (congrArg (Fin.val (n:=m)) h),fun _ => EChain.self _⟩)

private theorem starSize (n : Nat) : (star n).nodes.length = n+1 := by
  rw [star,GoucherSize.sizeGraft]
  simp [show (leaf C).nodes.length = 1 from rfl,List.map_const',Nat.add_comm]

theorem reflect {p : Small.Bi} {X Y : Bi} (which : p = F ∨ p = L)
    (hx : ¬ Has X) (hy : ¬ Has Y)
    (ax : ¬ E p (real (unary B X))) (ay : ¬ E p (real (unary B Y)))
    (le : X.nodes.length ≤ Y.nodes.length) : Enters X Y := by
  obtain ⟨A,⟨xa,ax'⟩,ga⟩ := rebuild hx
  obtain ⟨Z,⟨yz,zy⟩,gz⟩ := rebuild hy
  have bound := (EChain.mono ax').trans (le.trans (EChain.mono yz))
  apply into xa
  refine into ?_ zy
  rcases which with rfl|rfl
  · have target : E F (real (unary B split)) := by
      rw [← Patterns.realize_eq]
      exact Alphabet.fits_iff.mp (by decide +kernel)
    obtain ⟨i,rfl⟩ := chainForm ga (noBelow ax target ax')
    obtain ⟨j,rfl⟩ := chainForm gz (noBelow ay target zy)
    rw [chain,chain,EChain.stemSize,EChain.stemSize] at bound
    exact chainOrder (Nat.le_of_succ_le_succ bound)
  · have target : E L (real (unary B path)) := by
      rw [← Patterns.realize_eq]
      exact Alphabet.fits_iff.mp (by decide +kernel)
    obtain ⟨i,rfl⟩ := starForm ga (noBelow ax target ax')
    obtain ⟨j,rfl⟩ := starForm gz (noBelow ay target zy)
    rw [starSize,starSize] at bound
    exact starOrder (Nat.le_of_succ_le_succ bound)

#print axioms reflect
end TreeThree.PayloadOrder
