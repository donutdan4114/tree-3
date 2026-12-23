import TreeThree.DBinShape
import TreeThree.DModel

/-! The saturated construction reflects comparisons whenever a star is
missing. A real active arm contains another complete shell, so it cannot
land on any unary marker. -/
namespace TreeThree.DBin
open NativeBranches FundingShapes
open DModel (Obj raw)
open scoped Classical

def star (k : Nat) := graft C (fun i : Fin 3 => if i.val < k then leaf B else leaf C)
def Sparse (x : Bi) := ∃ k, ¬ Enters (star k) x

theorem subSparse {x y : Bi} (s : Sparse y) (e : Enters x y) : Sparse x := by
  obtain ⟨k,h⟩ := s
  exact ⟨k,fun cmp => h (EJ.into cmp e)⟩

theorem few {n : Nat} (xs : Fin n → Bi) (s : Sparse (graft C xs)) : count xs ≤ 2 := by
  by_contra h
  have le : 3 ≤ count xs := by omega
  let g := (Fintype.equivFin {i // Active (xs i)}).symm
  let f (i : Fin 3) := g (Fin.castLE le i)
  obtain ⟨k,no⟩ := s
  apply no
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,fun i => (f i).val,?_,?_⟩
  · exact fun _ _ eq => Fin.castLE_injective le (g.injective (Subtype.ext eq))
  intro i
  split
  · exact has (f i).property
  exact green (f i).property

noncomputable def build : Obj → Bi
  | .bare => shell B (n:=0) Fin.elim0
  | .blue X _ => shell B (fun _ : Fin 1 => X)
  | .one xs => shell C (fun i => if Active (raw (xs i)) then build (xs i) else raw (xs i))

structure Root where
  c : Fin 2
  n : Nat
  orig : Fin n → Bi
  cooked : Fin n → Bi

noncomputable def parts : Obj → Root
  | .bare => ⟨B,0,Fin.elim0,Fin.elim0⟩
  | .blue X _ => ⟨B,1,fun _ => X,fun _ => X⟩
  | .one xs => ⟨C,_,fun i => raw (xs i),fun i =>
      if Active (raw (xs i)) then build (xs i) else raw (xs i)⟩

theorem raw_eq (x : Obj) : raw x = graft (parts x).c (parts x).orig := by
  cases x <;> rfl

theorem build_eq (x : Obj) : build x = shell (parts x).c (parts x).cooked := by
  cases x <;> rw [build] <;> rfl

theorem activeBuild (x : Obj) : Active (build x) := by
  rw [build_eq]
  exact activeShell _ _

theorem hardBuild (x : Obj) : Hard (build x) := by
  rw [build_eq]
  exact hardShell _ _

theorem classify (x : Obj) (i : Fin (parts x).n) :
    (¬ Active ((parts x).cooked i) ∧ (parts x).orig i = (parts x).cooked i) ∨
    ∃ t, Active (raw t) ∧ (parts x).orig i = raw t ∧ (parts x).cooked i = build t := by
  cases x with
  | bare => exact i.elim0
  | blue X h => exact .inl ⟨fun a => h (has a),rfl⟩
  | one xs =>
    simp only [parts]
    split
    · rename_i h
      exact .inr ⟨xs i,h,rfl,rfl⟩
    rename_i h
    exact .inl ⟨h,rfl⟩

theorem isValid (x : Obj) (s : Sparse (raw x)) : Valid (parts x).c (parts x).cooked := by
  have keep (i : Fin (parts x).n) : Active ((parts x).cooked i) → Active ((parts x).orig i) := by
    rcases classify x i with ⟨no,_⟩|⟨_,h,e,_⟩
    · exact fun q => (no q).elim
    exact fun _ => e ▸ h
  constructor
  · have le := (monotone (xs:=(parts x).cooked) (ys:=(parts x).orig)
      id Function.injective_id keep).1
    apply le.trans
    cases x with
    | bare => exact (Fintype.card_subtype_le _).trans (by change Fintype.card (Fin 0) ≤ 2; simp)
    | blue X h => exact (Fintype.card_subtype_le _).trans (by change Fintype.card (Fin 1) ≤ 2; simp)
    | one xs => exact few _ s
  · cases x with
    | bare => exact fun _ i => i.elim0
    | blue X h => exact fun _ _ q => h (has q)
    | one xs => exact fun h => (by decide : C ≠ B) h |>.elim
  intro i a
  rcases classify x i with ⟨no,_⟩|⟨t,_,_,e⟩
  · exact (no a).elim
  rw [e]
  exact hardBuild t

theorem child (x : Obj) (i : Fin (parts x).n) :
    Enters ((parts x).orig i) (raw x) ∧
      ((parts x).orig i).nodes.length < (raw x).nodes.length := by
  rw [raw_eq]
  refine ⟨arm _ _,?_⟩
  rw [GoucherSize.sizeGraft]
  have h := NativeChildren.memberBound
    (List.mem_map.mpr ⟨i,StandardTree.memAll i,rfl⟩ :
      ((parts x).orig i).nodes.length ∈
        (List.finRange (parts x).n).map (fun j => ((parts x).orig j).nodes.length))
  omega

theorem lower (x : Obj) (i : Fin (parts x).n) {t : Obj} (e : (parts x).orig i = raw t)
    (s : Sparse (raw x)) : Sparse (raw t) ∧ (raw t).nodes.length < (raw x).nodes.length := by
  have h := child x i
  rw [e] at h
  exact ⟨subSparse s h.1,h.2⟩

theorem reflect (x y : Obj) (a : Sparse (raw x)) (b : Sparse (raw y))
    (cmp : Enters (build x) (build y)) : Enters (raw x) (raw y) := by
  rw [build_eq x,build_eq y] at cmp
  rcases shellCases (isValid x a) (isValid y b) cmp with ⟨eq,f,inj,hits⟩|⟨j,act,dive⟩
  · rw [raw_eq x,raw_eq y]
    apply (constructorLaw ..).mpr
    refine .inl ⟨eq,f,fun _ _ h => inj h,?_⟩
    intro i
    obtain ⟨step,back⟩ := hits i
    rcases classify y (f i) with ⟨no,same⟩|⟨v,_,rv,bv⟩
    · rw [same]
      rcases classify x i with ⟨_,unchanged⟩|⟨u,_,_,bu⟩
      · rwa [unchanged]
      rw [bu] at step
      exact (no (EJ.into (activeBuild u) step)).elim
    rcases classify x i with ⟨no,_⟩|⟨u,_,ru,bu⟩
    · rw [bv] at back
      exact (no (back (activeBuild v))).elim
    rw [ru,rv]
    rw [bu,bv] at step
    obtain ⟨sv,lt⟩ := lower y (f i) rv b
    exact reflect u v (lower x i ru a).1 sv step
  rcases classify y j with ⟨no,_⟩|⟨v,_,rv,bv⟩
  · exact (no act).elim
  rw [←build_eq x,bv] at dive
  obtain ⟨sv,lt⟩ := lower y j rv b
  have into := (child y j).1
  rw [rv] at into
  exact EJ.into (reflect x v a sv dive) into
termination_by (raw y).nodes.length
decreasing_by all_goals exact lt

#print axioms reflect
end TreeThree.DBin
