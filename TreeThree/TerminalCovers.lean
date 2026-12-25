import TreeThree.TerminalCoversFull

/-! Two different one-vertex covers are still available after excluding
the earlier free arm. For a branching forbidden root one may use a unary
parent and a change in the branching core. For a unary forbidden root,
grow the first fork or pass to the unary child. -/
noncomputable section
namespace TreeThree.AfterSpike.Terminal
open TreeResearch
open ProfileTrees (E)
open RayShape (node project child tipIn up upIn upSize bush)
open StarWarm (J graft arms leaves)
open PairStart (Big)
open MarkedCut (mid)
open SecondLift (Ext upExt extra extraExt raised raiseChild branchDive degreeDistinct)
variable {n d e : Nat} {f : Fin d → Tree 1} {g : Fin e → Tree 1} {A T X V : Tree 1}

theorem growBranch {T : Tree 1} (hn : 10 ≤ n) (a : Room n (node g)) (an : (node g).n = n+8)
    (many : 2 ≤ e) (t : Room n T) (tn : T.n ≤ n+10) (miss : ¬ E (node g) T) :
    ∃ V, Grow n (node g) T V ∧ ¬ E (up T) V := by
  obtain ⟨d,f,l,r,p⟩ := RayShape.split T
  have w := t.copy l r
  have no : ¬ E (node g) (node f) := fun h => miss (ProfileTrees.law.trans h r)
  have pos := ProfileTrees.mono w.1.1
  rw [UnaryWarm.jSize] at pos
  have width := SecondLift.positive (show 2 ≤ (node f).n by omega)
  have next : ∃ V, Grow n (node g) (node f) V ∧ ¬ E (up (node f)) V := by
    by_cases one : d = 1
    · subst d
      rw [RayShape.degOne] at w no p ⊢
      rw [upSize] at p
      obtain ⟨V,⟨h,b,m⟩,u⟩ := growBranch hn a an many w.lower (by omega)
        (fun h => no (ProfileTrees.law.trans h (upIn _)))
      exact ⟨_,⟨h.above,b.upward,fun z => m (branchDive many z)⟩,
        fun z => u (SecondLift.upCancel z)⟩
    rcases widths w (by omega) with full | narrow
    · subst d
      exact fullNext hn a an w (by omega) no
    by_cases hi : d < e
    · let i : Fin d := ⟨0,by omega⟩
      have ext := SecondLift.raised f i
      exact ⟨_,⟨ext,w.raiseOne (by omega) i,denyRaised hi no i⟩,
        degreeDistinct (by omega : 1 < d) ((upExt _).2.trans ext.2.symm)⟩
    have ext := extraExt f
    exact ⟨_,⟨ext,w.extraTip (by omega),fun h => hi (SecondLift.extraDegree no h)⟩,
      degreeDistinct (by omega : 1 < d+1) ((upExt _).2.trans ext.2.symm)⟩
  obtain ⟨V,⟨h,b,m⟩,z⟩ := next
  exact ⟨V,⟨h.change l p,b,m⟩,fun u => z (ProfileTrees.law.trans (RayShape.extend r) u)⟩
termination_by T.n
decreasing_by rw [p]; exact RayShape.smaller f 0

theorem childGrow (hn : 10 ≤ n) (a : Room n A) (t : Room n T) (tn : T.n = n+9)
    (miss : ¬ E A T) : ∃ V, Grow n A T V := by
  obtain ⟨e,g,h,k,_⟩ := RayShape.split A
  by_cases m : 2 ≤ e
  · exact ⟨_,upExt T,t.upward,
      fun u => miss (ProfileTrees.law.trans h (branchDive m (ProfileTrees.law.trans k u)))⟩
  obtain ⟨d,f,l,r,p⟩ := RayShape.split T
  have w := t.copy l r
  have no : ¬ E (node g) (node f) := fun u =>
    miss (ProfileTrees.law.trans h (ProfileTrees.law.trans u r))
  rcases widths w (by omega) with fullWidth|narrow
  · subst d
    obtain ⟨X,L,_,sz,lo,bin⟩ := full w
    exact ⟨_,graftGrow hn (ProfileTrees.law.trans l L) (p.trans sz) lo (by omega)
      (upExt X) (fun u => bin (branchDive (by decide : 2 ≤ 3) u))
      (fun u => noSmallRoot hn (a.copy h k) (by omega) (by rw [upSize];omega)
        (ProfileTrees.law.trans k u))⟩
  have pos := SecondLift.positive (show 2 ≤ (node f).n by omega)
  exact ⟨_,(extraExt f).change l p,w.extraTip (by omega),fun u =>
    (not_lt_of_ge (by omega : e ≤ d)) (SecondLift.extraDegree no (ProfileTrees.law.trans k u))⟩

theorem two (hn : 10 ≤ n) (a : Room n (node g)) (an : (node g).n = n+8)
    (t : Room n T) (tn : T.n = n+10) (miss : ¬ E (node g) T) :
    ∃ V W, Grow n (node g) T V ∧ Grow n (node g) T W ∧ ¬ E V W := by
  by_cases many : 2 ≤ e
  · obtain ⟨V,h,ne⟩ := growBranch hn a an many t tn.le miss
    exact ⟨_,V,⟨upExt T,t.upward,fun u => miss (branchDive many u)⟩,h,ne⟩
  have pos := SecondLift.positive (show 2 ≤ (node g).n by omega)
  have one : e = 1 := by omega
  subst e
  obtain ⟨d,f,l,r,p⟩ := RayShape.split T
  have w := t.copy l r
  have no : ¬ E (node g) (node f) := fun h => miss (ProfileTrees.law.trans h r)
  rcases widths w (by omega) with fullWidth | narrow
  · subst d
    obtain ⟨V,W,⟨h,b,m⟩,⟨h',b',m'⟩,ne⟩ := fullTwo hn a rfl w (by omega)
    exact ⟨_,_,⟨h.change l p,b,m⟩,⟨h'.change l p,b',m'⟩,ne⟩
  have width := SecondLift.positive (show 2 ≤ (node f).n by omega)
  have ext := (extraExt f).change l p
  have tip : Grow n (node g) T (node (extra f)) :=
    ⟨ext,w.extraTip (by omega),fun h => by have := SecondLift.extraDegree no h; omega⟩
  rw [RayShape.degOne] at a an no tip ⊢
  rw [upSize] at an
  by_cases single : d=1
  · subst d
    rw [RayShape.degOne] at w no l p
    rw [upSize] at p
    obtain ⟨V,⟨h,b,m⟩⟩ := childGrow hn a.lower w.lower (by omega)
      (fun h => no (RayShape.extend h))
    have h' := h.above.change l (by rw [upSize]; omega)
    exact ⟨_,_,⟨h',b.upward,fun u => m (SecondLift.upCancel u)⟩,tip,
      degreeDistinct (by decide : 1 < 1+1) (h'.2.trans ext.2.symm)⟩
  obtain ⟨i,m⟩ := shortRaise (by omega) no (by omega)
  have h := (SecondLift.raised f i).change l p
  exact ⟨_,_,⟨h,w.raiseOne (by omega) i,m⟩,tip,
    degreeDistinct (by omega : d < d+1) (h.2.trans ext.2.symm)⟩

#print axioms growBranch
#print axioms childGrow
#print axioms two
end TreeThree.AfterSpike.Terminal

namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open PairStart (Big)
open StarWarm (leaves)
variable {n : Nat} {A T : Tree 1}

def Cover (n : Nat) (A T X : Tree 1) :=
  Big (n+1) X ∧ Free n X ∧ ¬ E A X ∧ E T X ∧ X.n = n+11

theorem terminalCovers (eq : n+1 = leaves-1) (a : Big (n+1) A) (af : Free n A)
    (an : A.n = n+8) (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) (tn : T.n = n+10) :
    ∃ X Y, Cover n A T X ∧ Cover n A T Y ∧ ¬ E X Y := by
  have hn : 10 ≤ n := by unfold leaves at eq; omega
  obtain ⟨e,g,l,r,p⟩ := RayShape.split A
  have ar : Terminal.Room n A := ⟨a.1,af⟩
  obtain ⟨V,W,h,k,ne⟩ := Terminal.two hn (ar.copy l r) (by omega) ⟨t.1,tf⟩ tn
    (fun u => miss (ProfileTrees.law.trans l u))
  have convert {U} (z : Terminal.Grow n (RayShape.node g) T U) : Cover n A T U := by
    have := z.1.2
    exact ⟨⟨z.2.1.1,by omega⟩,z.2.1.2,fun u => z.2.2 (ProfileTrees.law.trans r u),
      z.1.1,by omega⟩
  exact ⟨V,W,convert h,convert k,ne⟩

#print axioms terminalCovers
end TreeThree.AfterSpike
end
