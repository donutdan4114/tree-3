import TreeThree.SecondLiftNode

/-! At least two one-vertex extensions of a tree of size at least four
avoid any given tree of the same or larger size which it avoids itself. -/
noncomputable section
namespace TreeThree.SecondLift
open TreeResearch RayShape
open ProfileTrees (E)
variable {d e : Nat} {f : Fin d → Tree 1} {g : Fin e → Tree 1}
variable {T Y A B C : Tree 1}

theorem Ext.change (h : Ext T B) (a : E A T) (eq : A.n = T.n) : Ext A B :=
  ⟨ProfileTrees.law.trans a h.1,by rw [eq,h.2]⟩

theorem Ext.above (h : Ext T B) : Ext (up T) (up B) :=
  ⟨extend h.1,by rw [upSize,upSize,h.2]; omega⟩

theorem branchExt (big : 2 ≤ T.n) :
    ∃ A : Tree 1, Ext T A ∧ ∀ B : Tree 1, B.n=T.n → ¬ E (up B) A := by
  obtain ⟨d,f,l,_,sz⟩ := RayShape.split T
  have h := (extraExt f).change l sz
  refine ⟨_,h,fun B eq => ?_⟩
  have := positive (show 2 ≤ (node f).n by omega)
  apply degreeDistinct (by omega : 1 < d+1)
  change (up B).n = _
  rw [upSize,h.2]
  omega

def ThreeExt (T : Tree 1) :=
  ∃ A B C, Ext T A ∧ Ext T B ∧ Ext T C ∧ ¬ E A B ∧ ¬ E A C ∧ ¬ E B C

theorem triple (big : 3 ≤ T.n) : ThreeExt T := by
  obtain ⟨d,f,l,_,sz⟩ := RayShape.split T
  have a := upExt T
  have c := (extraExt f).change l sz
  have nc : ¬ E (up T) (node (extra f)) :=
    degreeDistinct (by have := positive (show 2 ≤ (node f).n by omega); omega : 1 < d+1)
      (a.2.trans c.2.symm)
  have pos := positive (show 2 ≤ (node f).n by omega)
  by_cases h : d=1
  · subst d
    rw [degOne] at l sz
    obtain ⟨V,v,diff⟩ := branchExt (show 2 ≤ (f 0).n by rw [upSize] at sz; omega)
    have b := v.above.change l sz
    refine ⟨_,_,_,a,b,c,?_,nc,degreeDistinct (by decide : 1 < 2) (b.2.trans c.2.symm)⟩
    intro q
    exact diff _ rfl (ProfileTrees.law.trans (TrioNext.reverse l sz) (upCancel q))
  let i : Fin d := ⟨0,by omega⟩
  have b := (raised f i).change l sz
  exact ⟨_,_,_,a,b,c,degreeDistinct (by omega : 1 < d) (a.2.trans b.2.symm),nc,
    degreeDistinct (by omega : d < d+1) (b.2.trans c.2.symm)⟩

def Escape (T Y : Tree 1) :=
  ∃ A B, Ext T A ∧ Ext T B ∧ ¬ E A B ∧ ¬ E Y A ∧ ¬ E Y B

theorem chooseTwo (big : 3 ≤ T.n) (larger : T.n < Y.n) : Escape T Y := by
  obtain ⟨A,B,C,a,b,c,ab,ac,bc⟩ := triple big
  by_cases x : E Y A
  · have rev := TrioNext.reverse x (by have := a.2; have := ProfileTrees.mono x; omega)
    exact ⟨B,C,b,c,bc,fun y => ab (ProfileTrees.law.trans rev y),
      fun y => ac (ProfileTrees.law.trans rev y)⟩
  by_cases y : E Y B
  · have rev := TrioNext.reverse y (by have := b.2; have := ProfileTrees.mono y; omega)
    exact ⟨A,C,a,c,ac,x,fun z => bc (ProfileTrees.law.trans rev z)⟩
  exact ⟨A,B,a,b,ab,x,y⟩

theorem avoidBoth (big : 3 ≤ T.n) (ha : A.n = T.n+1) (hb : B.n = T.n+1) :
    ∃ C, Ext T C ∧ ¬ E A C ∧ ¬ E B C := by
  obtain ⟨U,V,u,v,uv,ua,va⟩ := chooseTwo big (show T.n < A.n by omega)
  by_cases y : E B U
  · have rev := TrioNext.reverse y (hb.trans u.2.symm)
    exact ⟨V,v,va,fun z => uv (ProfileTrees.law.trans rev z)⟩
  exact ⟨U,u,ua,y⟩

theorem branchEscape (many : 2 ≤ d) (big : 4 ≤ (node f).n)
    (eq : (node g).n = (node f).n) (miss : ¬ E (node g) (node f)) :
    Escape (node f) (node g) := by
  obtain ⟨h,b,small⟩ := shortGrowth many big
  have a := upExt (node f)
  have c := extraExt f
  have lift : E (node g) (node h) → 2 ≤ e ∧ e ≤ d :=
    shortDegree (by omega) (fun i => by rw [eq]; exact small i)
  have bc : ¬ E (node h) (node (extra f)) :=
    degreeDistinct (by omega : d < d+1) (b.2.trans c.2.symm)
  by_cases m : 2 ≤ e
  · have avoid : ¬ E (node g) (up (node f)) := fun h => miss (branchDive m h)
    by_cases q : E (node g) (node (extra f))
    · have high := extraDegree miss q
      exact ⟨_,_,a,b,degreeDistinct (by omega : 1<d) (a.2.trans b.2.symm),
        avoid,fun p => (not_le_of_lt high) (lift p).2⟩
    exact ⟨_,_,a,c,degreeDistinct (by omega : 1<d+1) (a.2.trans c.2.symm),avoid,q⟩
  exact ⟨_,_,b,c,bc,fun p => m (lift p).1,fun p => by have := extraDegree miss p; omega⟩

theorem unaryEscape (big : 4 ≤ (up T).n) (eq : (node g).n = (up T).n)
    (miss : ¬ E (node g) (up T)) : Escape (up T) (node g) := by
  have lo : 3 ≤ T.n := by rw [upSize] at big; omega
  by_cases m : 2 ≤ e
  · obtain ⟨C,c,diff,avoid⟩ := avoidBoth lo (A:=up T) (B:=node g)
      (upExt T).2 (eq.trans (upExt T).2)
    exact ⟨_,_,upExt (up T),c.above,fun h => diff (upCancel h),
      fun h => miss (branchDive m h),fun h => avoid (branchDive m h)⟩
  have pos := positive (show 2 ≤ (node g).n by omega)
  have size : e=1 := by omega
  subst e
  rw [degOne] at eq miss ⊢
  have old : ¬ E (g 0) T := fun h => miss (extend h)
  have len : (g 0).n = T.n := by rw [upSize,upSize] at eq; omega
  obtain ⟨A,B,a,b,ea,eb,diff,shared⟩ := RayShape.separate lo
  obtain ⟨C,c,avoid⟩ : ∃ C, Ext T C ∧ ¬ E (g 0) C := by
    by_cases h : E (g 0) A
    · exact ⟨B,⟨eb,b⟩,fun k => old (shared _ len h k)⟩
    exact ⟨A,⟨ea,a⟩,h⟩
  let f : Fin 1 → Tree 1 := fun _ => T
  have z : node f = up T := rfl
  have a' : Ext (up T) (node (extra f)) := extraExt f
  have no : ¬ E (up (g 0)) (node (extra f)) := by
    intro h
    have bad := extraDegree (f:=f) (g:=fun _ : Fin 1 => g 0) miss h
    omega
  exact ⟨_,_,c.above,a',degreeDistinct (by decide : 1 < 2)
    (c.above.2.trans a'.2.symm),fun h => avoid (upCancel h),no⟩

theorem escape (big : 4 ≤ T.n) (le : T.n ≤ Y.n) (miss : ¬ E Y T) : Escape T Y := by
  rcases le.eq_or_lt with eq|lt
  · obtain ⟨d,f,a,b,cf⟩ := RayShape.split T
    obtain ⟨e,g,k,l,cg⟩ := RayShape.split Y
    have no : ¬ E (node g) (node f) :=
      fun h => miss (ProfileTrees.law.trans k (ProfileTrees.law.trans h b))
    have start : Escape (node f) (node g) := by
      by_cases p : 2 ≤ d
      · exact branchEscape p (by omega) (by omega) no
      have pos := positive (show 2 ≤ (node f).n by omega)
      have size : d=1 := by omega
      subst d
      rw [degOne] at no cf ⊢
      exact unaryEscape (by omega) (by omega) no
    obtain ⟨U,V,u,v,diff,n1,n2⟩ := start
    exact ⟨U,V,u.change a cf,v.change a cf,diff,
      fun h => n1 (ProfileTrees.law.trans l h),fun h => n2 (ProfileTrees.law.trans l h)⟩
  exact chooseTwo (by omega) lt

#print axioms triple
#print axioms branchEscape
#print axioms unaryEscape
#print axioms escape
end TreeThree.SecondLift
end
