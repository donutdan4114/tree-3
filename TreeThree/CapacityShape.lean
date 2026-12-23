import TreeThree.Capacity
import NativeChartExtraction
import Mathlib.Data.Sym.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-! A root with a bounded unordered collection of children. We count
codes modulo mutual embedding by multisets, allowing root movement. -/
namespace TreeThree.Capacity
open StandardTree NativeChildren BinaryNative
open NativeBranches (real graft Enters constructorLaw)
open NativeGraft (comp child childMaps unchild childUnchild childInj)
open scoped Classical

abbrev Raw := NativeBranches.Tree 2
abbrev Pt := Point 2
noncomputable abbrev view (s : Raw) := top (real s)
def Same (p r : Pt) := Below p r ∧ Below r p

def Node (c : Fin 2) (k : Nat) (P : Pt → Prop) (p : Pt) :=
  p.tree.colour p.root = c ∧ (branches p).length = k ∧
    ∀ i : Branch p, P (pointAt p i)

def Level (c : Fin 2) (d : Nat) (P : Pt → Prop) (p : Pt) :=
  ∃ k ≤ d, Node c k P p

def Closed (P : Pt → Prop) := ∀ {p r}, Below p r → P r → P p

/-- Representatives of all mutual-embedding classes of a property. -/
def Spectrum (P : Pt → Prop) (n : Nat) :=
  ∃ rep : Fin n → Raw, (∀ i, P (view (rep i))) ∧
    (∀ i j, Same (view (rep i)) (view (rep j)) → i=j) ∧
    ∀ p, P p → ∃ i, Same p (view (rep i))

variable {n m k d : Nat} {P : Pt → Prop} {c : Fin 2}

theorem branchBound {p r : Pt} (f : Branch p → Branch r) (inj : ∀ i j, f i=f j → i=j) :
    (branches p).length ≤ (branches r).length := by
  apply finiteInjection (fun i => index r (f ((branches p).get i)))
  intro i j h
  exact getInj (branchesNodup p) (inj _ _
    ((getIndex r _).symm.trans ((congrArg (branches r).get h).trans (getIndex r _))))

theorem graftLength (c : Fin 2) (ks : Fin n → Raw) :
    (branches (view (graft c ks))).length=n := by
  let p := view (graft c ks)
  apply Nat.le_antisymm
  · apply finiteInjection (fun i => unchild ((branches p).get i))
    intro i j e
    exact getInj (branchesNodup p)
      ((childUnchild _).symm.trans ((congrArg (child c ks) e).trans (childUnchild _)))
  · apply finiteInjection (fun i => index p (child c ks i))
    intro i j h
    exact childInj c ks ((getIndex p _).symm.trans ((congrArg (branches p).get h).trans (getIndex p _)))

theorem graftNode (closed : Closed P) {ks : Fin n → Raw} (h : ∀ i, P (view (ks i))) :
    Node c n P (view (graft c ks)) := by
  refine ⟨?_,graftLength c ks,?_⟩
  · change (graft c ks).colour (NativeBranches.address _ _) = c
    rw [NativeGraft.rootAddress]
    rfl
  · intro j
    have below := (childMaps c ks (unchild j)).2
    rw [childUnchild] at below
    exact closed below (h _)

theorem view_iff {s t : Raw} : Below (view s) (view t) ↔ Enters s t :=
  whole.trans (NativeBranches.exact s t).symm

private theorem represent {p : Pt} (lab : p.tree.colour p.root = c)
    (ks : Fin (branches p).length → Raw)
    (rep : ∀ i, Same (pointAt p ((branches p).get i)) (view (ks i))) :
    Same p (view (graft c ks)) := by
  constructor
  · apply glue (g:=fun i => child c ks (index p i))
    · change _ = (graft c ks).colour (NativeBranches.address _ _)
      rw [NativeGraft.rootAddress]
      exact lab
    · intro i j eq
      exact (getIndex p _).symm.trans
        ((congrArg (branches p).get (childInj c ks eq)).trans (getIndex p _))
    · intro i
      have h := (rep (index p i)).1
      rw [getIndex] at h
      exact comp h (childMaps c ks _).1
  · exact NativeGraft.assign lab.symm (branches p).get
      (fun _ _ e => getInj (branchesNodup p) e) (fun i => (rep i).2)

private theorem permIndices {α : Type} {xs ys : List α} (h : xs.Perm ys) :
    ∃ f : Fin xs.length → Fin ys.length, Function.Injective f ∧ ∀ i, xs.get i=ys.get (f i) := by
  induction h with
  | nil => exact ⟨id,Function.injective_id,fun _ => rfl⟩
  | @cons x xs ys h ih =>
    obtain ⟨f,inj,eq⟩ := ih
    refine ⟨Fin.cases (0 : Fin (ys.length+1)) (fun i => (f i).succ),?_,?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [inj.eq_iff]
      exact fun eq => (Fin.succ_ne_zero _ eq.symm).elim
    · intro i
      cases i using Fin.cases
      · rfl
      · exact eq _
  | swap x y zs =>
    let swap : Fin (zs.length+2) → Fin (zs.length+2) :=
      Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))
    have inv (i) : swap (swap i) = i := by
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    refine ⟨swap,fun i j h => (inv i).symm.trans ((congrArg swap h).trans (inv j)),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  | trans _ _ ih jh =>
    obtain ⟨f,fi,fe⟩ := ih
    obtain ⟨g,gi,ge⟩ := jh
    exact ⟨g ∘ f,gi.comp fi,fun i => (fe i).trans (ge _)⟩

private def bag {α : Type} (f : Fin k → α) : Sym α k :=
  ⟨↑(List.ofFn f),by simp⟩

private theorem bagSurj {α : Type} (s : Sym α k) : ∃ f : Fin k → α, bag f = s := by
  obtain ⟨⟨xs⟩,h⟩ := s
  change xs.length = k at h
  subst k
  exact ⟨xs.get,Sym.ext (by simp [bag])⟩

private noncomputable def items {α : Type} (s : Sym α k) := (bagSurj s).choose
private theorem items_bag {α : Type} (s : Sym α k) : bag (items s) = s :=
  (bagSurj s).choose_spec

private theorem reorder {α : Type} {f g : Fin k → α} (eq : bag f = bag g) :
    ∃ h : Fin k → Fin k, Function.Injective h ∧ ∀ i, f i=g (h i) := by
  have perm : (List.ofFn f).Perm (List.ofFn g) :=
    Multiset.coe_eq_coe.mp (congrArg Sym.toMultiset eq)
  obtain ⟨h,inj,e⟩ := permIndices perm
  let a := Fin.cast (List.length_ofFn (f:=f)).symm
  let b := Fin.cast (List.length_ofFn (f:=g))
  refine ⟨b ∘ h ∘ a,?_,?_⟩
  · intro i j eq
    have u : h (a i) = h (a j) := Fin.ext (show (h (a i)).val = (h (a j)).val from
      congrArg (fun x : Fin k => x.val) eq)
    have w := congrArg Fin.val (inj u)
    exact Fin.ext w
  · intro i
    have he := e (a i)
    rw [List.get_ofFn,List.get_ofFn] at he
    exact he

private theorem sameBag {α : Type} {f g : Fin k → α} (h : Fin k → Fin k)
    (inj : Function.Injective h) (eq : ∀ i, f i=g (h i)) : bag f = bag g := by
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective h ⟨inj,Finite.surjective_of_injective inj⟩
  rw [show f = g ∘ σ from funext eq]
  exact Sym.ext (Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm g))

private theorem sameGraft {α : Type} {f g : Fin k → α} (rep : α → Raw) (c : Fin 2)
    (eq : bag f = bag g) : Below (view (graft c (rep ∘ f))) (view (graft c (rep ∘ g))) := by
  obtain ⟨h,inj,e⟩ := reorder eq
  apply view_iff.mpr
  apply (constructorLaw ..).mpr
  refine Or.inl ⟨rfl,h,fun _ _ => @inj _ _,?_⟩
  intro i
  rw [Function.comp_apply,Function.comp_apply,e]
  exact view_iff.mp (NativeGraft.identity _)

/-- A cycle of embeddings around a permutation of a finite family
forces every comparison on the cycle to hold in both directions. -/
private theorem back {a : Fin n → Pt} (h : Fin n → Fin n)
    (inj : Function.Injective h) (step : ∀ i, Below (a i) (a (h i))) (i : Fin n) :
    Below (a (h i)) (a i) := by
  let S := { j : Fin n // Below (a (h i)) (a j) }
  let F (j : S) : S := ⟨h j.val,comp j.property (step _)⟩
  have fi : Function.Injective F := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  obtain ⟨j,eq⟩ := Finite.surjective_of_injective fi ⟨h i,NativeGraft.identity _⟩
  have same : h j.val = h i := congrArg Subtype.val eq
  have z := j.property
  rw [inj same] at z
  exact z

private theorem strictChild (c : Fin 2) (ks : Fin k → Raw) (i : Fin k) :
    (ks i).nodes.length < (graft c ks).nodes.length := by
  have le : (ks i).nodes.length ≤ (NativeBranches.childAddresses ks).length := by
    unfold NativeBranches.childAddresses
    rw [List.length_flatMap]
    apply memberBound
    exact List.mem_map.mpr ⟨i,memAll i,by rw [List.length_map]⟩
  exact Nat.lt_succ_of_le le

private theorem matchRoot {c : Fin 2} (a : Fin n → Raw) (b : Fin m → Raw)
    (both : Same (view (graft c a)) (view (graft c b))) :
    ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i, Below (view (a i)) (view (b (f i))) := by
  rcases (constructorLaw ..).mp (view_iff.mp both.1) with ⟨_,f,inj,each⟩|⟨i,dive⟩
  · exact ⟨f,fun _ _ => inj _ _,fun i => view_iff.mpr (each i)⟩
  · have h := ProfileTrees.mono (whole.mp (comp both.2 (view_iff.mpr dive)))
    exact (Nat.not_le_of_gt (strictChild c b i) h).elim

private theorem equalNode {α : Type} (rep : α → Raw)
    (unique : ∀ i j, Same (view (rep i)) (view (rep j)) → i=j)
    {s t : Sym α k}
    (eq : Same (view (graft c (rep ∘ items s))) (view (graft c (rep ∘ items t)))) :
    s=t := by
  obtain ⟨f,fi,fe⟩ := matchRoot _ _ eq
  obtain ⟨g,gi,ge⟩ := matchRoot _ _ (show Same _ _ from ⟨eq.2,eq.1⟩)
  rw [←items_bag s,←items_bag t]
  apply sameBag f fi
  intro i
  have rev := back (a:=fun i => view (rep (items s i))) (g ∘ f)
    (gi.comp fi) (fun j => comp (fe j) (ge _)) i
  exact unique _ _ ⟨fe i,comp (ge _) rev⟩

private theorem liftSpectrum (closed : Closed P) (classes : Spectrum P n) (k : Nat) (c : Fin 2) :
    ∃ rep : Sym (Fin n) k → Raw, (∀ i, Node c k P (view (rep i))) ∧
      (∀ i j, Same (view (rep i)) (view (rep j)) → i=j) ∧
      ∀ p, Node c k P p → ∃ i, Same p (view (rep i)) := by
  obtain ⟨r,ok,unique,cover⟩ := classes
  refine ⟨fun s => graft c (r ∘ items s),fun _ => graftNode closed (fun _ => ok _),
    fun _ _ => equalNode r unique,?_⟩
  rintro p ⟨lab,len,all⟩
  subst k
  let a (i : Fin (branches p).length) := (cover _ (all ((branches p).get i))).choose
  have b := represent lab (r ∘ a) (fun i => (cover _ (all ((branches p).get i))).choose_spec)
  refine ⟨bag a,comp b.1 ?_,?_⟩
  · exact sameGraft r c (items_bag (bag a)).symm
  · exact comp (sameGraft r c (items_bag (bag a))) b.2

private theorem reindex {α : Type} [Fintype α] (n : Nat) (card : Fintype.card α=n)
    (rep : α → Raw) (ok : ∀ i, P (view (rep i)))
    (unique : ∀ i j, Same (view (rep i)) (view (rep j)) → i=j)
    (cover : ∀ p, P p → ∃ i, Same p (view (rep i))) : Spectrum P n := by
  subst n
  let e := (Fintype.equivFin α).symm
  refine ⟨rep ∘ e,fun _ => ok _,fun _ _ h => e.injective (unique _ _ h),?_⟩
  intro p hp
  obtain ⟨i,hi⟩ := cover p hp
  exact ⟨e.symm i,by simpa [Function.comp_apply] using hi⟩

theorem nodeSpectrum (closed : Closed P) (classes : Spectrum P n) (k : Nat) (c : Fin 2) :
    Spectrum (Node c k P) (Nat.multichoose n k) := by
  obtain ⟨r,ok,unique,cover⟩ := liftSpectrum closed classes k c
  exact reindex _ (by rw [Sym.card_sym_eq_multichoose,Fintype.card_fin]) r ok unique cover

private theorem sumMultichoose (n d : Nat) :
    (∑ i : Fin (d+1), Nat.multichoose n i.val) = Nat.multichoose (n+1) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc,Nat.multichoose_succ_succ]
    simp only [Fin.coe_castSucc,Fin.val_last,ih,Nat.add_comm]

theorem Same.arity {p r : Pt} (h : Same p r) :
    (branches p).length = (branches r).length := by
  have le {x y : Pt} (e : Same x y) : (branches x).length ≤ (branches y).length := by
    rcases (nativeMatchOrDive ..).mp e.1 with ⟨_,f,fi,_⟩|⟨v,dive⟩
    · exact branchBound f fi
    · exact (Nat.not_le_of_gt (smaller y v)
        (NativeChartExtraction.massMono (comp e.2 dive))).elim
  exact Nat.le_antisymm (le h) (le ⟨h.2,h.1⟩)

theorem levelSpectrum (closed : Closed P) (classes : Spectrum P n) (d : Nat) (c : Fin 2) :
    Spectrum (Level c d P) ((n+d).choose d) := by
  let α := Σ i : Fin (d+1), Sym (Fin n) i.val
  have card : Fintype.card α = (n+d).choose d := by
    unfold α
    rw [Fintype.card_sigma]
    simp only [Sym.card_sym_eq_multichoose,Fintype.card_fin]
    rw [sumMultichoose,Nat.multichoose_eq]
    rw [show n+1+d-1 = n+d by omega]
  have build := fun k => liftSpectrum closed classes k c
  let r (a : α) := (build a.1.val).choose a.2
  have rep (a : α) : Node c a.1.val P (view (r a)) := (build _).choose_spec.1 _
  refine reindex _ card r (fun i => ⟨i.1.val,Nat.le_of_lt_succ i.1.isLt,rep i⟩) ?_ ?_
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have eq : i=j := by
      apply Fin.ext
      have s := (rep ⟨i,x⟩).2.1
      have t := (rep ⟨j,y⟩).2.1
      exact s.symm.trans (h.arity.trans t)
    subst j
    exact congrArg (Sigma.mk i) ((build _).choose_spec.2.1 x y h)
  · rintro p ⟨k,bnd,node⟩
    obtain ⟨s,hs⟩ := (build k).choose_spec.2.2 p node
    exact ⟨⟨⟨k,Nat.lt_succ_of_le bnd⟩,s⟩,hs⟩

theorem Spectrum.size (s : Spectrum P n) : Size (fun T => P (top T)) n := by
  obtain ⟨r,ok,uniq,cover⟩ := s
  let f := real ∘ r
  refine ⟨(List.finRange n).map f,⟨?_,?_,?_⟩,by simp⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ok i
  · exact List.Pairwise.map f (fun i j ne both =>
      ne (uniq i j ⟨whole.mpr both.1,whole.mpr both.2⟩)) (finNodup _)
  · intro x hx
    obtain ⟨i,hi⟩ := cover _ hx
    exact ⟨f i,List.mem_map.mpr ⟨i,memAll i,rfl⟩,whole.mp hi.1,whole.mp hi.2⟩

#print axioms levelSpectrum
#print axioms Spectrum.size

end TreeThree.Capacity
