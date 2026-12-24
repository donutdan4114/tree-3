import TreeThree.SecondLiftTree

/-! Three immediate extensions of one arm. A tree at most two vertices
smaller than the arm can enter two options only if it already enters
the arm itself. Roots are allowed to move. -/
noncomputable section
namespace TreeThree.FourthFan
open TreeResearch RayShape SecondLift
open ProfileTrees (E)
variable {T D A B C : Tree 1} {d e : Nat} {f : Fin d → Tree 1} {g : Fin e → Tree 1}

/-- Raising the root and adding a leaf have no common new predecessor. -/
private theorem upLeaf (pos : 1 ≤ d) (h : E D (up (node f)))
    (k : E D (node (extra f))) : E D (node f) := by
  obtain ⟨_,g,l,r,_⟩ := RayShape.split D
  apply ProfileTrees.law.trans l
  by_contra no
  have high := extraDegree no (ProfileTrees.law.trans r k)
  exact no (branchDive (by omega) (ProfileTrees.law.trans r h))

/-- A tree newly entering through a unary parent must itself have a
unary root. The common root may therefore be stripped on both sides. -/
private theorem upBoth
    (sub : ∀ X, E X (up T) → E X B → E X T)
    (h : E D (up (up T))) (k : E D (up B)) : E D (up T) := by
  obtain ⟨e,g,l,r,sz⟩ := RayShape.split D
  apply ProfileTrees.law.trans l
  by_cases big : 2 ≤ e
  · exact branchDive big (ProfileTrees.law.trans r h)
  by_cases lo : 2 ≤ (node g).n
  · have pos := positive lo
    obtain rfl : e = 1 := by omega
    rw [degOne] at r ⊢
    exact extend (sub _ (upCancel (ProfileTrees.law.trans r h))
      (upCancel (ProfileTrees.law.trans r k)))
  have := D.nonempty
  exact ProfileTrees.law.trans (one (by omega)) (tipIn _)

/-- Stop the unary stem at a branching root or at size two. The
extension built there has two properties preserved when the stem
is put back. No size bound is needed in the first property. -/
private theorem stem {T : Tree 1} (lo : 2 ≤ T.n) :
    ∃ B, Ext T B ∧ (∀ X, E X (up T) → E X B → E X T) ∧
      (∀ g : Fin 2 → Tree 1, 4 ≤ (node g).n → E (node g) B → E (node g) T) := by
  obtain ⟨d,f,l,r,sz⟩ := RayShape.split T
  have pos := positive (show 2 ≤ (node f).n by omega)
  by_cases stop : 2 ≤ d ∨ T.n = 2
  · have z := (extraExt f).change l sz
    refine ⟨_,z,fun X h k => ProfileTrees.law.trans (upLeaf pos
      (ProfileTrees.law.trans h (extend l)) k) r,?_⟩
    intro g large h
    apply ProfileTrees.law.trans _ r
    by_contra no
    have := extraDegree no h
    have := ProfileTrees.mono h
    have := z.2
    omega
  obtain rfl : d = 1 := by omega
  rw [degOne] at l r sz
  rw [upSize] at sz
  obtain ⟨B,b,s,u⟩ := stem (T:=f 0) (by omega)
  refine ⟨_,b.above.change l (by rw [upSize]; omega),?_,?_⟩
  · intro X h k
    exact ProfileTrees.law.trans (upBoth s (ProfileTrees.law.trans h (extend l)) k) r
  intro g large h
  exact ProfileTrees.law.trans (u g large (branchDive (by decide) h))
    (ProfileTrees.law.trans (upIn _) r)
termination_by T.n
decreasing_by have := smaller f 0; omega

/-- A newly admitted tree cannot dive into a child after a root leaf
is added. Consequently it uses the full new root degree. -/
private theorem leafDegree (no : ¬ E (node g) (node f)) (sub : E (node g) (node (extra f))) :
    e = d+1 := by
  have high := extraDegree no sub
  rcases project sub with ⟨p,inj,_⟩|⟨i,h⟩
  · have := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  cases i using Fin.cases with
  | zero => exact (no (ProfileTrees.law.trans h (tipIn _))).elim
  | succ j => exact (no (ProfileTrees.law.trans (by simpa [extra] using h : E (node g) (f j))
      (child _ _))).elim

/-- Raising the smallest child leaves its size more than three below
the old total. A new large predecessor must use this child and must
have at least two children at its own root. -/
private theorem raisedDegree (i : Fin d) (short : (up (f i)).n+3 < (node f).n)
    (large : (node f).n ≤ (node g).n+2) (no : ¬ E (node g) (node f))
    (sub : E (node g) (node (raiseChild f i))) : 2 ≤ e ∧ e ≤ d := by
  rcases project sub with ⟨p,inj,h⟩|⟨j,h⟩
  · refine ⟨?_,NativeChildren.finiteInjection p (fun _ _ => @inj _ _)⟩
    have used : ∃ j, p j = i := by
      by_contra! off
      exact no (align p inj (fun j => by simpa [raiseChild,off j] using h j))
    obtain ⟨j,eq⟩ := used
    have a := h j
    simp only [eq,raiseChild,if_pos] at a
    have sz := ProfileTrees.mono a
    by_contra! low
    obtain rfl : e=1 := by have := j.isLt; omega
    have z : j=0 := Subsingleton.elim _ _
    rw [z] at sz
    rw [degOne,upSize] at large
    omega
  by_cases eq : j=i
  · subst j
    simp only [raiseChild,if_pos] at h
    have := ProfileTrees.mono h
    omega
  exact (no (ProfileTrees.law.trans (by simpa [raiseChild,eq] using h : E (node g) (f j))
    (child _ _))).elim

/-- The condition on a pair of one-vertex extensions. -/
def Overlap (T A B : Tree 1) : Prop :=
  ∀ D : Tree 1, T.n ≤ D.n+2 → E D A → E D B → E D T

theorem Overlap.symm (h : Overlap T A B) : Overlap T B A :=
  fun D sz l r => h D sz r l

/-- A family indexed by three choices with disjoint large new predecessors. -/
structure Fan (T : Tree 1) (L : Fin 3 → Tree 1) : Prop where
  ext : ∀ i, Ext T (L i)
  disjoint : ∀ {i j}, i ≠ j → Overlap T (L i) (L j)

private theorem make (a : Ext T A) (b : Ext T B) (c : Ext T C)
    (ab : Overlap T A B) (ac : Overlap T A C) (bc : Overlap T B C) :
    ∃ L, Fan T L := by
  have cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 :=
    (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i
  refine ⟨![A,B,C],?_,?_⟩
  · intro i
    rcases cases i with rfl|rfl|rfl
    · exact a
    · exact b
    exact c
  intro i j ne
  rcases cases i with rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl
  · exact (ne rfl).elim
  · exact ab
  · exact ac
  · exact ab.symm
  · exact (ne rfl).elim
  · exact bc
  · exact ac.symm
  · exact bc.symm
  exact (ne rfl).elim

private theorem branching (big : 8 ≤ (node f).n) (many : 2 ≤ d) :
    ∃ L, Fan (node f) L := by
  obtain ⟨i,_,small⟩ := Finset.exists_min_image Finset.univ (fun j => (f j).n)
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨j,ne⟩ := other many i
  have short : (up (f i)).n+3 < (node f).n := by
    have least := small j (Finset.mem_univ _)
    have both := twoSizes (f:=f) ne
    rw [upSize]
    omega
  refine make (upExt _) (extraExt f) (raised f i)
    (fun _ _ h k => upLeaf (by omega) h k) ?_ ?_
  · intro D sz h k
    obtain ⟨_,g,l,r,n⟩ := RayShape.split D
    apply ProfileTrees.law.trans l
    by_contra no
    have z := raisedDegree i short (g:=g) (by omega) no (ProfileTrees.law.trans r k)
    exact no (branchDive z.1 (ProfileTrees.law.trans r h))
  intro D sz h k
  obtain ⟨_,g,l,r,n⟩ := RayShape.split D
  apply ProfileTrees.law.trans l
  by_contra no
  have z := raisedDegree i short (g:=g) (by omega) no (ProfileTrees.law.trans r k)
  exact (not_lt_of_ge z.2) (extraDegree no (ProfileTrees.law.trans r h))

private theorem unary (big : 8 ≤ (up T).n) : ∃ L, Fan (up T) L := by
  obtain ⟨C,c,s,u⟩ := stem (T:=T) (by rw [upSize] at big; omega)
  let f : Fin 1 → Tree 1 := fun _ => T
  refine make (upExt (up T)) (extraExt f) c.above
    (fun _ _ h k => upLeaf (f:=f) le_rfl h k) (fun _ _ => upBoth s) ?_
  intro D sz h k
  obtain ⟨e,g,l,r,n⟩ := RayShape.split D
  apply ProfileTrees.law.trans l
  by_contra no
  obtain rfl : e=2 := leafDegree (f:=f) no (ProfileTrees.law.trans r h)
  have z := branchDive (by decide : 2 ≤ 2) (ProfileTrees.law.trans r k)
  exact no (ProfileTrees.law.trans (u g (by omega) z) (upIn _))

/-- Three one-vertex extensions with pairwise separation, at every
tree of size at least eight. -/
theorem fan (big : 8 ≤ T.n) : ∃ L, Fan T L := by
  obtain ⟨d,f,l,r,n⟩ := RayShape.split T
  have start : ∃ L, Fan (node f) L := by
    by_cases h : 2 ≤ d
    · exact branching (by omega) h
    have pos := positive (show 2 ≤ (node f).n by omega)
    obtain rfl : d=1 := by omega
    rw [degOne] at n ⊢
    exact unary (by omega)
  obtain ⟨L,w⟩ := start
  refine ⟨L,fun i => (w.ext i).change l n,?_⟩
  intro i j ne D sz a b
  exact ProfileTrees.law.trans (w.disjoint ne D (by omega) a b) r

variable {L : Fin 3 → Tree 1} {i j : Fin 3}

theorem Fan.atMostOne (w : Fan T L) (large : T.n ≤ D.n+2) (no : ¬ E D T)
    (left : E D (L i)) (right : E D (L j)) : i=j := by
  by_contra ne
  exact no (w.disjoint ne D large left right)

/-- The options really are distinct, even up to mutual embedding. -/
theorem Fan.distinct (w : Fan T L) (ne : i ≠ j) : ¬ E (L i) (L j) := by
  intro h
  have sz := (w.ext i).2
  have e := w.disjoint ne (L i) (by omega) (ProfileTrees.law.refl _) h
  have := ProfileTrees.mono e
  omega

theorem Fan.exception (w : Fan T L) (large : T.n ≤ D.n+2) (no : ¬ E D T) :
    ∃ i, ∀ j, j ≠ i → ¬ E D (L j) := by
  by_cases h : ∃ i, E D (L i)
  · obtain ⟨i,m⟩ := h
    exact ⟨i,fun _ ne e => ne (w.atMostOne large no e m)⟩
  exact ⟨0,fun j _ e => h ⟨j,e⟩⟩

theorem Fan.avoidOne (w : Fan T L) (large : T.n ≤ D.n+2) (no : ¬ E D T) :
    ∃ i j, i ≠ j ∧ ¬ E D (L i) ∧ ¬ E D (L j) := by
  obtain ⟨k,h⟩ := w.exception large no
  obtain ⟨i,j,ne,a,b⟩ :=
    (by decide : ∀ k : Fin 3, ∃ i j, i ≠ j ∧ i ≠ k ∧ j ≠ k) k
  exact ⟨i,j,ne,h i a,h j b⟩

theorem Fan.avoidTwo (w : Fan T L) (a : T.n ≤ A.n+2) (b : T.n ≤ B.n+2)
    (na : ¬ E A T) (nb : ¬ E B T) : ∃ i, ¬ E A (L i) ∧ ¬ E B (L i) := by
  obtain ⟨i,j,ne,u,v⟩ := w.avoidOne a na
  by_cases e : E B (L i)
  · exact ⟨j,v,fun h => ne (w.atMostOne b nb e h)⟩
  exact ⟨i,u,e⟩

#print axioms fan
#print axioms Fan.atMostOne
#print axioms Fan.distinct
#print axioms Fan.exception
#print axioms Fan.avoidOne
#print axioms Fan.avoidTwo
end TreeThree.FourthFan
end
