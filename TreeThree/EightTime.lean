import TreeThree.ShiftOne
import TreeThree.FifthDelay

/-! The first move after either seven-turn row must contain the
unused fourth pattern. A seven-vertex tree would be interchangeable
with the preceding tree, contradicting the uniqueness of turn seven. -/
namespace TreeThree.EightTime
open TreeResearch
open Small (Bi E hit)
open FundingShapes (unary B)
open NativeBranches (real)
open ShiftReplay (Moves)
open Phase (Best)
open Seven (leaves)
open SixClass (allowed double)

variable {p Y T : Bi} {w : FundingShapes.Bi} {xs : List Bi}

theorem existsFirst (r : Shift.Order p Y w) (best : Best 8 (Moves p Y w) xs) :
    ∃ T ys, xs = T::ys := by
  have ok : Moves p Y w (real (unary B w)) := ShiftGood.unitValid r .root
  exact Phase.starts best ok (r.payload.size.le.trans (by decide : 4 ≤ 8))

theorem prependSeven (r : Shift.Order p Y w) (opt : Best 8 (Moves p Y w) xs) :
    Best 7 (allowed hit p Y (double (unary B w))) (leaves (unary B w) 0 0 :: xs) := by
  obtain ⟨ok,sz⟩ := Seven.valid r.row 0 0
  refine ⟨⟨sz.le,fun _ m => (opt.2.1 _ m).2,opt.1⟩,?_,?_⟩
  · intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ok
    exact (opt.2.1 _ m).1
  change (_ :: xs).length = SixClass.value hit p Y (double (unary B w))
  rw [List.length_cons,BlueOnly.split Seventh.gaps r.row,Nat.add_comm]
  exact congrArg (1+·) opt.2.2

theorem attach (r : Shift.Order p Y w) (opt : Best 8 (Moves p Y w) xs) :
    Best 5 (DGoal.Eligible p) (Y :: double (unary B w) :: leaves (unary B w) 0 0 :: xs) :=
  SixClass.prepend r.row.follow (SixClass.prependSix r.row (prependSeven r opt))

theorem marked (r : Shift.Order p Y w) (opt : Best 8 (Moves p Y w) (T::xs)) :
    E (real (unary B w)) T := by
  obtain ⟨q,h,sub⟩ : ∃ q, Fifth.link p q ∧ E (real (unary B w)) q := by
    rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨_,.inl ⟨rfl,rfl⟩,DUnique.reverse T5.chain.require rfl⟩
    exact ⟨_,.inr ⟨rfl,rfl⟩,DUnique.reverse T5.stars.require rfl⟩
  have time : 8 ≤ Ladder.horizon := by
    have := Fifth.span
    have := SafeBoost.priorSize
    omega
  exact ProfileTrees.law.trans sub (Fifth.occurs
    (pre:=[Y,double (unary B w),leaves (unary B w) 0 0]) (tail:=xs) h (attach r opt) time)

theorem notSeven (r : Shift.Order p Y w) (opt : Best 8 (Moves p Y w) (T::xs)) : T.n ≠ 7 := by
  intro eq
  let Z := leaves (unary B w) 0 0
  have hZ : Z.n = 7 := (Seven.valid r.row 0 0).2
  have before : ¬ E Z T := (opt.2.1 T (.head _)).2
  have after : ¬ E T Z := fun e => before (DUnique.reverse e (eq.trans hZ.symm))
  have orig := prependSeven r opt
  have swap : Best 7 (allowed hit p Y (double (unary B w))) (T::Z::xs) := by
    refine ⟨⟨eq.le,?_,hZ.le.trans (by decide : 7 ≤ 8),?_,opt.1.2.2⟩,?_,orig.2.2⟩
    · intro U m
      rcases List.mem_cons.mp m with rfl|m
      · exact after
      exact opt.1.2.1 _ m
    · exact fun U m => (opt.2.1 U (.tail _ m)).2
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact (opt.2.1 _ (.head _)).1
    rcases List.mem_cons.mp m with rfl|m
    · exact (Seven.valid r.row 0 0).1
    exact (opt.2.1 _ (.tail _ m)).1
  obtain ⟨U,ys,e,_,back,_⟩ := Seventh.seventh r.row swap
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  exact before back

theorem first (r : Shift.Order p Y w) (opt : Best 8 (Moves p Y w) (T::xs)) :
    E (real (unary B w)) T ∧ T.n ≠ 7 := ⟨marked r opt,notSeven r opt⟩

#print axioms existsFirst
#print axioms attach
#print axioms first
end TreeThree.EightTime
