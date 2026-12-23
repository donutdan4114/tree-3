import TreeThree.EJPlan
import TreeThree.EJPreludeMarker
import TreeThree.EFunded

/-! Every branch at the root after L₁ is either entirely green, a
single blue star, or a green chain ending in a forest of blue stars. -/
namespace TreeThree.ELOne
open NativeBranches FundingShapes EJ
open EChain (Obj raw star)
open Small (E)
open EFunded (Eligible)

def P := OpeningFour.four .stem 1 1 0 1
def banned := fork C (leaf B) (leaf C)

inductive Record where
  | plain (T : Bi) (clear : ¬ Has T)
  | bare (k : Nat)
  | chain (d : Nat) {n : Nat} (pos : 0 < n) (ks : Fin n → Nat)

def cluster {n : Nat} (ks : Fin n → Nat) := graft C (fun i => star (ks i))

def Record.orig : Record → Bi
  | .plain T _ => T
  | .bare k => star k
  | .chain d _ ks => stem C d (cluster ks)

private theorem forbid {n : Nat} {ys : Fin n → Bi} {i j : Fin n}
    (no : ¬ Enters banned (graft C ys)) (b : Has (ys i)) (g : Enters (leaf C) (ys j)) :
    i = j := by
  by_contra ne
  apply no
  apply (constructorLaw ..).mpr
  let f (z : Fin 2) := if z.val=0 then i else j
  refine .inl ⟨rfl,f,?_,?_⟩
  · intro x y
    rcases EJPrelude.twoCases x with rfl|rfl <;> rcases EJPrelude.twoCases y with rfl|rfl <;>
      simp [f,ne,Ne.symm ne]
  intro x
  rcases EJPrelude.twoCases x with rfl|rfl
  · exact b
  exact g

private theorem oneChild {n : Nat} {ys : Fin n → Obj}
    (no : ¬ Enters banned (raw (.one ys))) (mark : Has (raw (.one ys)))
    (other : ¬ ∀ i, ∃ k, ys i = .zero k) : n = 1 := by
  rw [raw] at no mark
  obtain ⟨i,b⟩ := hasNode.mp mark
  have green : Enters (leaf C) (raw (ys i)) := by
    by_contra bad
    apply other
    intro j
    cases eq : ys j with
    | zero k => exact ⟨k,rfl⟩
    | one zs =>
      have g : Enters (leaf C) (raw (ys j)) := by
        rw [eq,raw]
        exact (constructorLaw ..).mpr (.inl ⟨rfl,Fin.elim0,fun u => u.elim0,fun u => u.elim0⟩)
      exact (bad ((forbid (i:=i) (j:=j) no b g).symm ▸ g)).elim
  have unique (j : Fin n) : i=j := by
    cases e : ys j with
    | zero k =>
      apply Eq.symm
      apply forbid (i:=j) (j:=i) no _ green
      rw [e,raw]
      exact hasRoot _
    | one zs =>
      apply forbid (i:=i) (j:=j) no b
      rw [e,raw]
      exact (constructorLaw ..).mpr (.inl ⟨rfl,Fin.elim0,fun u => u.elim0,fun u => u.elim0⟩)
  have le := NativeChildren.finiteInjection (fun _ : Fin n => (0 : Fin 1))
    (fun j k _ => (unique j).symm.trans (unique k))
  have pos := i.isLt
  omega

theorem represent (x : Obj) (ok : ¬ Enters banned (raw x)) :
    ∃ t : Record, t.orig = raw x := by
  induction x with
  | zero k => exact ⟨.bare k,rfl⟩
  | @one n ys ih =>
    by_cases mark : Has (raw (.one ys))
    · by_cases all : ∀ i, ∃ k, ys i = .zero k
      · obtain ⟨i,_⟩ := hasNode.mp mark
        have pos := i.isLt
        let ks (j : Fin n) := (all j).choose
        have eq (j : Fin n) : raw (ys j) = star (ks j) := by
          rw [(all j).choose_spec]; rfl
        refine ⟨.chain 0 (by omega : 0 < n) ks,?_⟩
        rw [Record.orig,FundingShapes.stem,cluster,raw,funext eq]
      have count := oneChild ok mark all
      subst n
      have eq : raw (.one ys) = unary C (raw (ys 0)) := by
        rw [raw,unary]
        congr 1
        funext i
        rw [Subsingleton.elim i (0 : Fin 1)]
      rw [eq] at ok mark ⊢
      obtain ⟨r,hr⟩ := ih 0 (fun e =>
        ok (into e (rootChild (a:=fun _ : Fin 1 => raw (ys 0)) 0)))
      cases r with
      | plain T clear =>
        obtain ⟨_,has⟩ := hasNode.mp mark
        rw [Record.orig] at hr
        exact (clear (hr.symm ▸ has)).elim
      | bare k =>
        rw [Record.orig] at hr
        exact ⟨.chain 0 (by decide : 0 < 1) (fun _ => k),by rw [←hr]; rfl⟩
      | chain d p ks =>
        rw [Record.orig] at hr
        exact ⟨.chain (d+1) p ks,by rw [←hr]; rfl⟩
    exact ⟨.plain _ mark,rfl⟩

inductive Plan where
  | pure (k : Nat)
  | mixed {n : Nat} (ts : Fin n → Record)

def Plan.orig : Plan → Bi
  | .pure k => star k
  | .mixed ts => graft C (fun i => (ts i).orig)

theorem existsPlan (x : Obj) (ok : ¬ Enters (unary C banned) (raw x)) :
    ∃ t : Plan, t.orig = raw x := by
  cases x with
  | zero k => exact ⟨.pure k,rfl⟩
  | @one n ys =>
    have no (i : Fin n) : ¬ Enters banned (raw (ys i)) := by
      intro e
      exact ok ((constructorLaw ..).mpr (.inl
        ⟨rfl,fun _ => i,fun _ _ _ => Subsingleton.elim (α:=Fin 1) _ _,fun _ => e⟩))
    let ts (i : Fin n) := (represent (ys i) (no i)).choose
    refine ⟨.mixed ts,?_⟩
    rw [Plan.orig,raw]
    exact congrArg (graft C) (funext fun i => (represent (ys i) (no i)).choose_spec)

private theorem existsEligible (T : Small.Bi) (h : Eligible P T) :
    ∃ t : Plan, t.orig = raw (EChain.view (BinaryNative.top T)) := by
  have base : E P (real (unary C banned)) := by
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  apply existsPlan
  intro e
  obtain ⟨a⟩ := base
  obtain ⟨b⟩ := (NativeBranches.exact ..).mp e
  obtain ⟨c⟩ := (EChain.original h.1).2
  exact h.2 ⟨c.comp (b.comp a)⟩

noncomputable def plan (T : Small.Bi) : Plan := by
  classical
  exact if h : Eligible P T then (existsEligible T h).choose else .pure 0

theorem selected {T : Small.Bi} (h : Eligible P T) :
    (plan T).orig = raw (EChain.view (BinaryNative.top T)) := by
  rw [plan,dif_pos h]
  exact (existsEligible T h).choose_spec

#print axioms selected
end TreeThree.ELOne
