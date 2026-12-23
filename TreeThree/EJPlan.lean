import TreeThree.EChain
import TreeThree.EJPreludeDefs

/-! Separate each vertex's old children from its direct zero stars.
Only the order of siblings changes in this representation. -/
namespace TreeThree.EJ
open NativeBranches FundingShapes
open EChain (Obj)

inductive Old where
  | node {m : Nat} (ks : List Nat) (xs : Fin m → Old)

def join {m n : Nat} (a : Fin m → Bi) (b : Fin n → Bi) : Fin (m+n) → Bi :=
  Fin.addCases a b

@[simp] theorem join_left {m n : Nat} (a : Fin m → Bi) (b : Fin n → Bi) (i : Fin m) :
    join a b (i.castAdd n) = a i := Fin.addCases_left _

@[simp] theorem join_right {m n : Nat} (a : Fin m → Bi) (b : Fin n → Bi) (j : Fin n) :
    join a b (Fin.natAdd m j) = b j := Fin.addCases_right _

def stars (ks : List Nat) (j : Fin ks.length) := EChain.star (ks.get j)

def source : Old → Bi
  | .node ks xs => graft C (join (fun i => source (xs i)) (stars ks))

def Same (s t : Bi) := Enters s t ∧ Enters t s

theorem into {a b c : Bi} (h : Enters a b) (k : Enters b c) : Enters a c := by
  obtain ⟨f⟩ := (NativeBranches.exact ..).mp h
  obtain ⟨g⟩ := (NativeBranches.exact ..).mp k
  exact (NativeBranches.exact ..).mpr ⟨g.comp f⟩

theorem rootChild {n : Nat} {a : Fin n → Bi} (i : Fin n) :
    Enters (a i) (graft C a) := by
  apply (NativeBranches.exact ..).mpr
  apply BinaryNative.whole.mp
  exact (StandardTree.nativeMatchOrDive ..).mpr
    (.inr ⟨NativeGraft.child C a i,(NativeGraft.childMaps C a i).1⟩)

theorem sameAt {m n : Nat} {a : Fin m → Bi} {b : Fin n → Bi}
    (f : Fin m → Fin n) (inj : ∀ i j, f i = f j → i=j)
    (onto : ∀ j, ∃ i, f i = j) (ok : ∀ i, Same (a i) (b (f i))) :
    Same (graft C a) (graft C b) := by
  refine ⟨(constructorLaw ..).mpr (.inl ⟨rfl,f,inj,fun i => (ok i).1⟩),?_⟩
  let g (j : Fin n) := (onto j).choose
  have section_ (j : Fin n) : f (g j) = j := (onto j).choose_spec
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,g,fun i j eq => (section_ i).symm.trans
    ((congrArg f eq).trans (section_ j)),?_⟩
  intro i
  have h := (ok (g i)).2
  rwa [section_] at h

private theorem partition {n : Nat} (R : Fin n → Prop) :
    ∃ m r, ∃ a : Fin m → Fin n, ∃ b : Fin r → Fin n,
      (∀ i, R (a i)) ∧ (∀ i, ¬ R (b i)) ∧
      Function.Injective a ∧ Function.Injective b ∧
      ∀ j, (∃ i, a i = j) ∨ ∃ i, b i = j := by
  classical
  let f := (Fintype.equivFin {i // R i}).symm
  let g := (Fintype.equivFin {i // ¬R i}).symm
  refine ⟨_,_,fun i => (f i).val,fun i => (g i).val,fun i => (f i).property,
    fun i => (g i).property,fun _ _ e => f.injective (Subtype.ext e),
    fun _ _ e => g.injective (Subtype.ext e),?_⟩
  intro j
  by_cases h : R j
  · exact .inl ⟨f.symm ⟨j,h⟩,by simp⟩
  exact .inr ⟨g.symm ⟨j,h⟩,by simp⟩

def Split (x : Obj) := (∃ t : Old, Same (source t) (EChain.raw x)) ∨
  ∃ k, x = .zero k

private theorem splitNode {n : Nat} (xs : Fin n → Obj) (good : ∀ i, Split (xs i)) :
    ∃ t : Old, Same (source t) (EChain.raw (.one xs)) := by
  let R (i : Fin n) := ∃ t : Old, Same (source t) (EChain.raw (xs i))
  obtain ⟨m,r,a,b,ha,hb,ia,ib,all⟩ := partition R
  have zer (i : Fin r) : ∃ k, xs (b i) = .zero k := (good _).resolve_left (hb i)
  let ks := List.ofFn (fun i => (zer i).choose)
  let ys (i : Fin m) := (ha i).choose
  let cast (i : Fin ks.length) := i.cast (List.length_ofFn (f:=fun i => (zer i).choose))
  let f : Fin (m+ks.length) → Fin n := Fin.addCases a (fun i => b (cast i))
  have left (i : Fin m) : f (i.castAdd ks.length) = a i := Fin.addCases_left _
  have right (i : Fin ks.length) : f (Fin.natAdd m i) = b (cast i) := Fin.addCases_right _
  refine ⟨.node ks ys,?_⟩
  rw [source,EChain.raw]
  apply sameAt f
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp only [left,right]
    · exact fun e => congrArg _ (ia e)
    · exact fun e => (hb _ (e ▸ ha _)).elim
    · exact fun e => (hb _ (e.symm ▸ ha _)).elim
    · intro e
      have val := congrArg Fin.val (ib e)
      exact congrArg _ (Fin.ext val)
  · intro j
    rcases all j with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨i.castAdd _,left _⟩
    let k := i.cast (show r = ks.length by simp [ks])
    exact ⟨Fin.natAdd m k,right k⟩
  intro i
  cases i using Fin.addCases with
  | left i =>
    rw [join_left,left]
    exact (ha i).choose_spec
  | right i =>
    rw [join_right,right,(zer _).choose_spec,EChain.raw,stars,List.get_ofFn]
    exact ⟨EChain.self _,EChain.self _⟩

theorem splitAll (x : Obj) : Split x := by
  induction x with
  | zero k => exact .inr ⟨k,rfl⟩
  | one xs ih => exact .inl (splitNode xs ih)

def Has (X : Bi) := Enters (leaf B) X

theorem hasRoot {n : Nat} (xs : Fin n → Bi) : Has (graft B xs) :=
  (constructorLaw ..).mpr (.inl ⟨rfl,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩)

theorem hasNode {n : Nat} {xs : Fin n → Bi} :
    Has (graft C xs) ↔ ∃ i, Has (xs i) := by
  constructor
  · intro h
    rcases (constructorLaw ..).mp h with ⟨bad,_⟩|dive
    · contradiction
    exact dive
  exact fun h => (constructorLaw ..).mpr (.inr h)

theorem noGreen : ¬ Has (leaf C) := by
  intro h
  obtain ⟨i,_⟩ := hasNode.mp h
  exact i.elim0

theorem hasSource {m : Nat} {xs : Fin m → Old} {ks : List Nat} :
    Has (source (.node ks xs)) ↔ 0 < ks.length ∨ ∃ i, Has (source (xs i)) := by
  rw [source,hasNode]
  constructor
  · rintro ⟨i,h⟩
    cases i using Fin.addCases with
    | left i => rw [join_left] at h; exact .inr ⟨i,h⟩
    | right j => exact .inl (by have := j.isLt; omega)
  rintro (h|⟨i,h⟩)
  · refine ⟨Fin.natAdd m ⟨0,h⟩,?_⟩
    rw [join_right]
    exact hasRoot _
  exact ⟨i.castAdd _,by rw [join_left]; exact h⟩

end TreeThree.EJ
