import TreeThree.LadderReplay
import TreeThree.PayloadOrder
import TreeThree.MustPlay

/-! Small patterns that avoid both fourth moves embed in a common
bounded-depth, bounded-width tree. Its inverse image is covered by
the corresponding level of the replay. -/
namespace TreeThree.Ladder
open NativeBranches FundingShapes
open DModel (Obj raw view)
open DGoal (F L Safe Eligible)
open Small (E)
open TreeResearch GlobalExchange
open EChain (tag)

def Low (x : Obj) := ¬ E F (real (raw x)) ∧ ¬ E L (real (raw x))

theorem chainFree (n : Nat) :
    ¬ E F (real (unary B (stem C n (leaf C)))) := by
  have r : E (real (unary B T5.forkTop)) F := T5.chain.avoid
  intro h
  have bridge := (NativeBranches.exact ..).mpr (ProfileTrees.law.trans r h)
  rcases (constructorLaw ..).mp bridge with ⟨_,_,_,a⟩|⟨_,k⟩
  · exact EJPrelude.noStem (by decide : 1 < 2) n (a 0)
  exact EChain.blue_not_stem _ n (EJ.into (EJ.hasRoot _) k)

theorem liftBlue {X Y : Bi} (e : Enters X Y) : Enters (unary B X) (unary B Y) :=
  (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ h => h,fun _ => e⟩)

theorem tinyBlue {X : Bi} (clear : ¬ EJ.Has X) (low : Low (.blue X clear)) :
    Enters (unary B X) (tag 2) := by
  have le : X.nodes.length ≤ 2 := by
    by_contra h
    have a := PayloadOrder.reflect (.inl (rfl : F=F)) (EChain.blue_not_stem _ 2)
      clear (chainFree 2) low.1 (by rw [EChain.stemSize]; omega)
    exact low.2 (ProfileTrees.law.trans T5.chain.require ((NativeBranches.exact ..).mp (liftBlue a)))
  exact liftBlue (PayloadOrder.reflect (.inl (rfl : F=F)) clear (EChain.blue_not_stem _ 1)
    low.1 (chainFree 1) (by rw [EChain.stemSize]; exact le))

theorem subLow {n : Nat} {xs : Fin n → Obj} (a : Low (.one xs)) (i : Fin n) : Low (xs i) := by
  have e := (NativeBranches.exact ..).mp (EJ.rootChild (a:=fun j => raw (xs j)) i)
  exact ⟨fun f => a.1 (ProfileTrees.law.trans f e),fun f => a.2 (ProfileTrees.law.trans f e)⟩

theorem branches {n : Nat} (xs : Fin n → Bi) : n ≤ mass xs := by
  have h (l : List (Fin n)) : l.length ≤ (l.map fun i => (xs i).nodes.length).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have a := List.length_pos_of_mem (xs i).root
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  simpa [mass] using h (List.finRange n)

theorem childSize {n : Nat} (xs : Fin n → Bi) (i : Fin n) :
    (xs i).nodes.length < (graft C xs).nodes.length := by
  rw [GoucherSize.sizeGraft]
  have h := NativeChildren.memberBound
    (List.mem_map.mpr ⟨i,StandardTree.memAll i,rfl⟩ :
      (xs i).nodes.length ∈ (List.finRange n).map (fun j => (xs j).nodes.length))
  omega

section
variable [Width]

theorem holds {k : Nat} (x : Obj) (low : Low x) (small : (raw x).nodes.length ≤ width+3)
    (depth : (raw x).nodes.length ≤ k) : Enters (raw x) (obstruction k) := by
  have positive : 0 < (raw x).nodes.length := List.length_pos_of_mem (raw x).root
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    have up : Enters (tag 2) (obstruction (k+1)) := by
      have all (m : Nat) : Enters (tag 2) (obstruction m) := by
        induction m with
        | zero => exact EChain.self _
        | succ m h => exact EJ.into h (fanUp _ (by omega))
      exact all _
    cases x with
    | bare => exact EJ.into (EJ.hasRoot _) up
    | blue X no => exact EJ.into (tinyBlue no low) up
    | @one n xs =>
      have arity : n ≤ width+2 := by
        have b := branches (fun i => raw (xs i))
        rw [raw,GoucherSize.sizeGraft] at small
        exact b.trans (show ((List.finRange n).map (fun i => (raw (xs i)).nodes.length)).sum ≤ width+2 by omega)
      apply (constructorLaw ..).mpr
      refine .inl ⟨rfl,Fin.castLE arity,fun _ _ e => Fin.castLE_injective arity e,?_⟩
      intro i
      have lt : (raw (xs i)).nodes.length < (raw (.one xs)).nodes.length :=
        childSize (fun j => raw (xs j)) i
      exact ih _ (subLow low i) (by omega) (by omega) (List.length_pos_of_mem (raw (xs i)).root)

theorem covers {X : Small.Bi} (a : Safe X) (sz : X.n ≤ width+3) :
    E X (real (obstruction (width+3))) := by
  obtain ⟨f,g⟩ := DModel.original a.1.1
  have ok : Low (view X) := ⟨fun e => a.1.2 (ProfileTrees.law.trans e g),
    fun e => a.2 (ProfileTrees.law.trans e g)⟩
  have sm := (DModel.size a.1.1).le.trans sz
  exact ProfileTrees.law.trans f ((NativeBranches.exact ..).mp (holds _ ok sm sm))

end

theorem price {X : Small.Bi} {t : Nat} (a : Safe X) (small : X.n ≤ 7) (clock : t ≤ 8) :
    8589934589 + 950000000 * peak t (fun Y => Opening.after Small.hit OpeningHC.D Y ∧ ¬ E X Y)
      ≤ min (DFour.residual F) (DFour.residual L) := by
  letI : Width := ⟨4⟩
  apply le_trans _ T5.both
  apply Nat.add_le_add_left
  refine replay (k:=6) (by decide +kernel) (by omega) (fun _ h => h.1) ?_
  intro T h e
  exact h.2 (ProfileTrees.law.trans (covers a small)
    (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) (DModel.original h.1).2))

theorem early {p X : Small.Bi} {pre tail : List Small.Bi} (which : p = F ∨ p = L)
    (opt : Phase.Best 5 (Eligible p) (pre ++ X :: tail)) (atMost : pre.length ≤ 2) :
    ¬ Safe X := by
  intro a
  have play := (splitLegal opt.1).2.1
  have length := opt.2.2
  change (pre ++ X :: tail).length = DFour.residual p at length
  have small : X.n ≤ 5 + pre.length := play.1
  have cap := (peakSpec (5+pre.length+1) (fun Y => Opening.after Small.hit OpeningHC.D Y ∧ ¬ E X Y)).2
    tail play.2.2 (fun T h => ⟨(opt.2.1 _ (List.mem_append_right _ (.tail _ h))).1,play.2.1 _ h⟩)
  have bad := price a (by omega) (by omega : 5+pre.length+1 ≤ 8)
  rw [List.length_append,List.length_cons] at length
  rcases which with rfl|rfl <;> omega

#print axioms covers
#print axioms price
#print axioms early
end TreeThree.Ladder
