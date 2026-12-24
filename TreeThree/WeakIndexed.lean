import TreeThree.WeakExact

/-! An indexed statement using only vertex sets, ancestry, and infima.
The colour map has singleton codomain and never enters the definition
of fits. No condition fixes the image of the root. -/
namespace TreeThree.WeakIndexed
open TreeResearch GlobalExchange
open FriedmanOrderBridge (Rooted IsInf Emb Indexed indexedIff table order
  tableEmbedding orderEmbedding infSpec ancIff uniqueInf)
open GoucherRuns (weak)

def fits (S T : Rooted 1) : Prop :=
  ∃ f : Fin S.n → Fin T.n, Function.Injective f ∧
    (∀ x y, S.anc x y → T.anc (f x) (f y)) ∧
    ∀ x y z, IsInf S x y z → IsInf T (f x) (f y) (f z)

theorem iffEmb (S T : Rooted 1) : fits S T ↔ Nonempty (Emb S T) := by
  constructor
  · rintro ⟨f,inj,_,p⟩
    exact ⟨⟨f,fun {_ _} e => inj e,fun _ => Subsingleton.elim _ _,fun {_ _ _} h => p _ _ _ h⟩⟩
  rintro ⟨e⟩
  refine ⟨e.map,fun _ _ h => e.one h,?_,fun _ _ _ h => e.preserves h⟩
  intro x y h
  have a := infSpec S x y
  rw [(ancIff ..).mp h] at a
  exact (e.preserves a).2.1

/-- Index i = 0 denotes the first move, whose allowance is n+1. -/
def playable (n m : Nat) : Prop :=
  ∃ T : Fin m → Rooted 1,
    (∀ i, (T i).n ≤ i.val+1+n) ∧ ∀ i j, i.val < j.val → ¬ fits (T i) (T j)

theorem spectrum (n m : Nat) : playable n m ↔
    ∃ xs : List (Tree 1), TreeLegal (n+1) xs ∧ xs.length = m := by
  constructor
  · rintro ⟨f,sz,bad⟩
    refine ⟨List.ofFn (fun i => table (f i)),(indexedIff _ _ _ _).mp ⟨?_,?_⟩,List.length_ofFn⟩
    · intro i
      change (f i).n ≤ n+1+i.val
      have := sz i
      omega
    intro i j lt h
    exact bad i j lt ((iffEmb ..).mpr ((tableEmbedding ..).mpr h))
  rintro ⟨xs,h,rfl⟩
  have rep : List.ofFn xs.get = xs := by apply List.ext_getElem <;> simp
  have ix := (indexedIff _ _ (n+1) xs.get).mpr (rep ▸ h)
  refine ⟨fun i => order (xs.get i),?_,?_⟩
  · intro i
    change (xs.get i).n ≤ _
    have := ix.1 i
    omega
  intro i j lt e
  exact ix.2 i j lt ((orderEmbedding ..).mp ((iffEmb ..).mp e))

theorem hasMax (n : Nat) : playable n (weak n) ∧ ∀ m, playable n m → m ≤ weak n := by
  obtain ⟨xs,ok,_,len⟩ := (peakSpec (n+1) (fun _ : Tree 1 => True)).1
  refine ⟨(spectrum ..).mpr ⟨xs,ok,len⟩,?_⟩
  intro m h
  obtain ⟨ys,good,rfl⟩ := (spectrum ..).mp h
  exact (peakSpec (n+1) (fun _ : Tree 1 => True)).2 ys good (fun _ _ => trivial)

theorem three : playable 3 844424930131960 ∧ ∀ m, playable 3 m → m ≤ 844424930131960 := by
  rw [←WeakExact.value]
  exact hasMax 3

#print axioms three
end TreeThree.WeakIndexed
