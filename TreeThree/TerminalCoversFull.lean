import TreeThree.TerminalCoversBase

/-! At a full root the forbidden spike forces a single nontrivial
branch. It can be enlarged inside the binary class. -/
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

theorem full {f : Fin (n+2) → Tree 1} (r : Room n (node f)) :
    ∃ X, E (node f) (graft (n+1) X) ∧ E (graft (n+1) X) (node f) ∧
      (node f).n = n+2+X.n ∧ 2 ≤ X.n ∧ ¬ E (bush 3) X := by
  obtain ⟨X,u,l⟩ := singleArm r.2.1
  have price := Nat.le_antisymm (ProfileTrees.mono l) (ProfileTrees.mono u)
  rw [StarWarm.price] at price
  have size := ProfileTrees.mono r.1.1
  rw [UnaryWarm.jSize] at size
  exact ⟨X,l,u,price,by omega,fun h => r.2.2 (ProfileTrees.law.trans (MixedWarm.extend h) u)⟩

theorem graftRoom (hn : 10 ≤ n) (lo : 2 ≤ X.n) (sz : X.n ≤ 9) (bin : ¬ E (bush 3) X) :
    Room n (graft (n+1) X) := by
  have sm : ¬ E (StarWarm.A (n+1)) X := StarWarm.smallNo (by omega)
  exact ⟨OneSpare.graftMid lo sm,OneSpare.noTwo (by simp) sm,fun h => bin (StarWarm.reflect h)⟩

theorem graftGrow (hn : 10 ≤ n) (l : E T (graft (n+1) X)) (p : T.n = n+2+X.n)
    (lo : 2 ≤ X.n) (sz : X.n ≤ 8) (ext : Ext X V) (bin : ¬ E (bush 3) V)
    (miss : ¬ E A (graft (n+1) V)) : Grow n A T (graft (n+1) V) := by
  have sz' := ext.2
  exact ⟨⟨ProfileTrees.law.trans l (MixedWarm.extend ext.1),
    by rw [StarWarm.price]; omega⟩,graftRoom hn (by omega) (by omega) bin,miss⟩

theorem noSmallRoot (hn : 10 ≤ n) (r : Room n (node g)) (lt : e < n+2)
    (sz : X.n ≤ 9) : ¬ E (node g) (graft (n+1) X) := by
  obtain ⟨i,m⟩ := Inside.down lt r.1.1
  have small (j : Fin (n+2)) : ¬ E (J (n+1)) (arms (n+1) X j) := by
    apply StarWarm.noSmall
    rw [UnaryWarm.jSize]
    cases j using Fin.cases with
    | zero => simp [arms]; omega
    | succ j => simp [arms]
  intro hit
  rcases project hit with ⟨p,_,t⟩|⟨j,t⟩
  · exact small (p i) (ProfileTrees.law.trans m (t i))
  exact small j (ProfileTrees.law.trans r.1.1 t)

theorem binaryNext (big : 2 ≤ X.n) (small : X.n ≤ 8) (bin : ¬ E (bush 3) X)
    (sz : A.n = 6) (miss : ¬ E A X) :
    ∃ V, Ext X V ∧ ¬ E (bush 3) V ∧ ¬ E A V := by
  obtain ⟨e,g,l,u,p⟩ := RayShape.split A
  by_cases b : 2 ≤ e
  · exact ⟨up X,upExt X,fun h => bin (branchDive (by decide : 2 ≤ 3) h),
      fun h => miss (ProfileTrees.law.trans l (branchDive b (ProfileTrees.law.trans u h)))⟩
  have pos := SecondLift.positive (show 2 ≤ (node g).n by omega)
  have one : e = 1 := by omega
  subst e
  rw [RayShape.degOne] at l u p
  rw [upSize] at p
  obtain ⟨V,v,k,_,h⟩ := branchAlt (A:=g 0) big (by omega) bin
    (fun m => miss (ProfileTrees.law.trans l m))
  exact ⟨V,v,k,fun m => h (ProfileTrees.law.trans u m)⟩

theorem fullNext (hn : 10 ≤ n) (a : Room n (node g)) (an : (node g).n=n+8)
    {f : Fin (n+2) → Tree 1} (t : Room n (node f)) (tn : (node f).n ≤ n+10)
    (miss : ¬ E (node g) (node f)) :
    ∃ V, Grow n (node g) (node f) V ∧ ¬ E (up (node f)) V := by
  obtain ⟨X,l,u,p,lo,bin⟩ := full t
  have sm : X.n ≤ 8 := by omega
  have useAlt : ∃ V, Ext X V ∧ ¬ E (bush 3) V ∧ ¬ E (node g) (graft (n+1) V) := by
    rcases widths a (by omega) with h|h
    · subst e
      obtain ⟨W,l',u',p',_,_⟩ := full a
      obtain ⟨V,v,k,m⟩ := binaryNext (A:=W) lo sm bin (by omega)
        (fun e => miss (ProfileTrees.law.trans l' (ProfileTrees.law.trans (MixedWarm.extend e) u)))
      exact ⟨V,v,k,fun hit => m (StarWarm.reflect (ProfileTrees.law.trans u' hit))⟩
    exact ⟨up X,upExt _,fun m => bin (branchDive (by decide : 2 ≤ 3) m),
      noSmallRoot hn a (by omega) (by rw [upSize]; omega)⟩
  obtain ⟨V,v,k,m⟩ := useAlt
  have w := graftGrow hn l p lo sm v k m
  exact ⟨_,w,degreeDistinct (by omega : 1 < n+2) ((upExt _).2.trans w.1.2.symm)⟩

theorem fullTwo (hn : 10 ≤ n) (a : Room n (node g)) (one : e = 1)
    {f : Fin (n+2) → Tree 1} (t : Room n (node f)) (tn : (node f).n = n+10) :
    ∃ V W, Grow n (node g) (node f) V ∧ Grow n (node g) (node f) W ∧ ¬ E V W := by
  obtain ⟨X,l,_,p,lo,bin⟩ := full t
  obtain ⟨V,v,k,no,_⟩ := branchAlt (A:=X) lo (by omega) bin (StarWarm.noSmall (by rw [upSize];omega))
  have z := v.2
  exact ⟨_,_,graftGrow hn l p lo (by omega) (upExt X)
      (fun m => bin (branchDive (by decide : 2 ≤ 3) m))
      (noSmallRoot hn a (by omega) (by rw [upSize];omega)),
    graftGrow hn l p lo (by omega) v k (noSmallRoot hn a (by omega) (by omega)),
    fun hit => no (StarWarm.reflect hit)⟩

#print axioms full
#print axioms graftRoom
#print axioms graftGrow
#print axioms noSmallRoot
#print axioms binaryNext
#print axioms fullNext
#print axioms fullTwo
end TreeThree.AfterSpike.Terminal
end
