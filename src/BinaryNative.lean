import BinaryCompiler

namespace BinaryNative
open StandardTree TreeResearch NativeChildren
open NativeBranches (real address addressInj addressMeet)
open CompilerMarkers (marker pair)
open BinarySpine (TreePoint)
open BinaryClassification (IsBinary)

/-- The ternary star has its root at index zero followed by its three leaves. -/
noncomputable def star : Tree 1 := real (marker 3 1)
local instance : NeZero star.n := ⟨by decide +kernel⟩
noncomputable abbrev top (t : Tree q) : Point q := ⟨t,NativeAddresses.root t⟩

theorem whole {s t : Tree q} : Below (top s) (top t) ↔ Nonempty (Embedding s t) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨e.f,fun {_ _} h => e.inj (NativeAddresses.above ..) (NativeAddresses.above ..) h,
      fun _ => e.colour (NativeAddresses.above ..),fun _ _ => e.inf (NativeAddresses.above ..) (NativeAddresses.above ..)⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨e.f,fun _ => NativeAddresses.above ..,fun _ _ h => e.inj h,
      fun _ => e.label _,fun _ _ => e.infimum _ _⟩⟩

private theorem indices (i : V star) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
  have h : i.val<4 := i.isLt
  by_cases a : i.val=0; exact Or.inl (Fin.ext a)
  by_cases b : i.val=1; exact Or.inr (Or.inl (Fin.ext b))
  by_cases c : i.val=2; exact Or.inr (Or.inr (Or.inl (Fin.ext c)))
  exact Or.inr (Or.inr (Or.inr (Fin.ext (by change i.val=3; omega))))

private theorem starMeet (i j : V star) : star.meet i j=if i=j then i else (0 : Fin 4) := by
  apply addressInj (marker 3 1); rw [show star.meet i j=(real (marker 3 1)).meet i j from rfl,addressMeet]
  rcases indices i with rfl|rfl|rfl|rfl <;> rcases indices j with rfl|rfl|rfl|rfl <;> rfl

private theorem starFrom (t : TreePoint) (r : V t.tree) (under : Anc t.tree t.root r)
    (kids : Fin 3 → Branch (⟨t.tree,r⟩ : TreePoint)) (inj : ∀ i j, kids i=kids j → i=j) :
    Below (top star) t := by
  let f : V star → V t.tree := Fin.cases r (fun i => (kids i).val)
  have anc (i : Fin 3) : Anc t.tree r (f i.succ) := (kids i).property.1
  have strict (i : Fin 3) : f 0≠f i.succ := (kids i).property.2.1
  refine ⟨⟨f,?_,?_,fun _ => Subsingleton.elim _ _,?_⟩⟩
  · intro x _; exact Fin.cases under (fun i => trans under (anc i)) x
  · intro x y _ _; refine Fin.cases ?_ (fun i => ?_) x <;> refine Fin.cases ?_ (fun j => ?_) y
    · exact fun _ => rfl
    · exact fun e => ((strict _ e).elim)
    · exact fun e => ((strict _ e.symm).elim)
    · exact fun e => congrArg Fin.succ (inj _ _ (Subtype.ext e))
  · intro x y _ _
    rw [starMeet]
    refine Fin.cases ?_ (fun i => ?_) x <;> refine Fin.cases ?_ (fun j => ?_) y
    · exact (t.tree.idem _).symm
    · exact (anc _).symm
    · rw [if_neg (Fin.succ_ne_zero i),t.tree.comm]; exact (anc i).symm
    · by_cases eq : i=j
      · subst j; simp only [if_pos,t.tree.idem]
      · rw [if_neg (fun h => eq (Fin.succ_inj.mp h))]
        exact (splitMeet (kids i).property (kids j).property (refl _) (refl _)
          (fun h => eq (inj _ _ (Subtype.ext h)))).symm

private theorem starForces (t : TreePoint) (e : MapBelow (top star) t) : ¬IsBinary t := by
  intro bin
  let z : Fin 4 := 0
  let at_ : TreePoint := ⟨t.tree,e.f z⟩
  have all (x : V star) : Anc star (top star).root x := NativeAddresses.above star x
  have src (i : Fin 3) : Anc star z i.succ := by
    change star.meet z i.succ=z; rw [starMeet]; rfl
  have reach (i : Fin 3) : ∃ b : Branch at_, Anc t.tree b.val (e.f i.succ) := by
    have le := mapsAnc e (all z) (src i)
    have ne : e.f z≠e.f i.succ := fun eq => Fin.succ_ne_zero i ((e.inj (all _) (all _) eq).symm)
    obtain ⟨k,child,below⟩ := branchExists le ne; exact ⟨⟨k,child⟩,below⟩
  let b (i : Fin 3) := (reach i).choose
  have good (i) : Anc t.tree (b i).val (e.f i.succ) := (reach i).choose_spec
  have distinct (i j : Fin 3) (eq : b i=b j) : i=j := by
    apply Classical.byContradiction; intro diff
    have under := glb (good i) (show Anc t.tree (b i).val (e.f j.succ) by rw [eq]; exact good j)
    have inf := e.inf (all i.succ) (all j.succ)
    rw [starMeet,if_neg (fun h => diff (Fin.succ_inj.mp h))] at inf
    rw [←inf] at under
    exact (b i).property.2.1 (anti (b i).property.1 under)
  have count := finiteInjection (fun i => index at_ (b i)) (fun i j eq => distinct i j (indexInj' eq))
  have cap : (branches at_).length≤2 := bin _ (e.region (all z))
  omega
where indexInj' {q : Nat} {p : Point q} {i j : Branch p} (e : index p i=index p j) : i=j :=
  (getIndex p i).symm.trans ((congrArg (branches p).get e).trans (getIndex p j))

/-- Exact native characterization. The star may enter anywhere below the
specified root. No fixed-root convention is used. -/
theorem binaryIff (t : TreePoint) : IsBinary t ↔ ¬Below (top star) t := by
  constructor
  · rintro bin ⟨e⟩; exact starForces t e bin
  · intro none r under
    apply Nat.le_of_not_gt; intro big
    let at_ : TreePoint := ⟨t.tree,r⟩
    let ix (i : Fin 3) : Fin (branches at_).length := ⟨i.val,by change _ < (branches (⟨t.tree,r⟩ : TreePoint)).length; have := i.isLt; omega⟩
    let kids (i : Fin 3) := (branches at_).get (ix i)
    exact none (starFrom t r under kids (fun i j eq => Fin.ext
      (congrArg (fun k : Fin (branches at_).length => k.val) (getInj (branchesNodup _) eq))))

/-- A fully instantiated compiler on the actual standard trees. -/
theorem lemma4 (H : Nat) (large : 64≤H) (P : Tree 1) (binary : IsBinary (top P)) (small : P.n≤H) :
    ∃ F : Tree 1 → Tree 1,
      (∀ T, ∃ a b, F T=real (pair a b)) ∧
      (∀ T, ¬Nonempty (Embedding P T) → IsBinary (top (F T)) ∧ (F T).n≤(H+2)^(8*H)*T.n) ∧
      ∀ S T, ¬Nonempty (Embedding P S) → ¬Nonempty (Embedding P T) →
        Nonempty (Embedding (F S) (F T)) → Nonempty (Embedding S T) := by
  have cap : mass (top P)≤H := by rw [NativeChildren.full]; exact small
  let c := BinaryCompiler.compile H (top P) binary cap
  refine ⟨fun T => real (c.code (top T)),?_,?_,?_⟩
  · intro T; obtain ⟨a,b,eq⟩ := c.branching (top T); exact ⟨a,b,congrArg real eq⟩
  · intro T no
    have a : ¬Below (top P) (top T) := fun h => no (whole.mp h)
    refine ⟨(binaryIff _).mpr (fun h => c.binary _ a ((NativeBranches.exact ..).mpr (whole.mp h))),?_⟩
    have cost := c.size _ a
    rw [NativeChildren.full] at cost
    have bound := Nat.mul_le_mul_right T.n (BinaryBudget.unitBound H large)
    change (c.code (top T)).nodes.length≤_
    omega
  · intro S T s t emb
    exact whole.mp (c.reflects _ _ (fun h => s (whole.mp h)) (fun h => t (whole.mp h))
      ((NativeBranches.exact ..).mpr emb))

#print axioms binaryIff
#print axioms lemma4
end BinaryNative
