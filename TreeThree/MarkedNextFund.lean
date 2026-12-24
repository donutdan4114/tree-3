import TreeThree.MarkedNextDuo

/-! The six temporary pairs cover the replay overhead. The first
two have incomparable first arms of the same size. The other four
use a strictly decreasing stem above the pure companion. -/
namespace TreeThree.MarkedNext
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (Outside Inside peak peakSpec Affordable)
open Small (E)
open Shift (Payload Clean)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter frameMatch main)

variable {p Y T U : Small.Bi} {w z X A D : Bi} {t n m : Nat}
  {xs : Fin n → Bi} {ys : Fin m → Bi}

open NineMix (blueMatch blueEnter)
variable {F V W Z : Bi}


private noncomputable def credit (w V : Bi) (k : Nat) (D : Bi) (n : Nat) :=
  real (duo w (shield k D) (stem C n V))

private noncomputable def cash (w A V : Bi) : List Small.Bi :=
  [credit w V 3 A 0,credit w V 2 (unary C A) 0,
   credit w V 2 A 3,credit w V 2 A 2,credit w V 2 A 1,credit w V 2 A 0]

private theorem raised (d : ¬Has V) (k : Nat) :
    ¬ Has (stem C k V) ∧ Enters V (stem C k V) ∧
      (stem C k V).nodes.length = V.nodes.length + k := by
  induction k with
  | zero => exact ⟨d,EChain.self _,rfl⟩
  | succ k ih =>
    refine ⟨?_,into ih.2.1 (SevenArms.up _),?_⟩
    · intro e
      obtain ⟨_,sub⟩ := hasNode.mp e
      exact ih.1 sub
    rw [FundingShapes.stem,T5.unarySize,ih.2.2,Nat.add_assoc]

private theorem cashMember (m : T ∈ cash w A V) (a : Clean A) :
    ∃ k D n, T = credit w V k D n ∧ 2 ≤ k ∧ Enters A D ∧ Clean D := by
  simp only [cash,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,rfl,by decide,EChain.self _,a⟩
  · exact ⟨_,_,_,rfl,by decide,SevenArms.up _,ShiftGood.unitClean a⟩
  all_goals exact ⟨_,_,_,rfl,by decide,EChain.self _,a⟩

private theorem cashSize (s : Payload w) (v : ¬Has V) (k n : Nat) (D : Bi) :
    (credit w V k D n).n = 5 + (D.nodes.length+k+1+(V.nodes.length+n)) := by
  change (duo _ _ _).nodes.length = _
  rw [duoSize s,shieldSize,(raised v n).2.2]

private theorem cashPlay (s : Payload w) (a : Clean A) (v : ¬Has V)
    (cap : 5 + (A.nodes.length + V.nodes.length) ≤ t) :
    TreeLegal (t+4) (cash w A V) := by
  have first : ¬ E (credit w V 3 A 0) (credit w V 2 (unary C A) 0) := by
    intro e
    have sub := (duoOrder s (shieldBlue (by decide : 0 < 3) A)
      (shieldClean 2 (ShiftGood.unitClean a)) v ((NativeBranches.exact ..).mpr e)).1
    obtain ⟨i,h⟩ := forcedDive _ _ _ _ (by decide : 3 < 4) sub
    have le : (shield 3 A).nodes.length ≤
        (DiagonalNext.arms (leaf B) 2 (unary C A) i).nodes.length := EChain.mono h
    rw [shieldSize,DiagonalNext.arms] at le
    split at le
    · rw [T5.unarySize] at le
      omega
    rw [show (leaf B).nodes.length = 1 from rfl] at le
    omega
  have over {k : Nat} {D : Bi} (gt : A.nodes.length + 3 < (shield k D).nodes.length)
      (pos : 0 < k) (j : Nat) : ¬ E (credit w V k D 0) (credit w V 2 A j) := by
    intro h
    have le := EChain.mono (duoOrder s (shieldBlue pos D) (shieldClean 2 a)
      (raised v j).1 ((NativeBranches.exact ..).mpr h)).1
    rw [shieldSize 2 A] at le
    omega
  have down (i j : Nat) (lt : i < j) : ¬ E (credit w V 2 A j) (credit w V 2 A i) := by
    intro e
    have le := ProfileTrees.mono e
    rw [cashSize s v,cashSize s v] at le
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp,trivial⟩
  · rw [cashSize s v]; omega
  · intro U m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact first
    all_goals exact over (by rw [shieldSize]; omega) (by decide) _
  · rw [cashSize s v,T5.unarySize]; omega
  · intro U m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    all_goals exact over (by rw [shieldSize,T5.unarySize]; omega) (by decide) _
  · rw [cashSize s v]; omega
  · intro U m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    all_goals exact down _ _ (by decide)
  · rw [cashSize s v]; omega
  · intro U m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    all_goals exact down _ _ (by decide)
  · rw [cashSize s v]; omega
  · intro U m
    obtain rfl := List.mem_singleton.mp m
    exact down _ _ (by decide)
  rw [cashSize s v]; omega

theorem funded (r : Shift.Order p Y w) (high : 11 ≤ t) (g : Double p Y w T)
    {rest : List Small.Bi} (ok : TreeLegal t (T::rest)) (all : ∀ V ∈ rest, Complex p Y w V) :
    ∃ after, TreeLegal (t+(t-7)) after ∧ after.length = 6+rest.length ∧
      ∀ V ∈ after, Double p Y w V := by
  obtain ⟨A,V,a,v,eq⟩ := duoCases r g
  have fit : 5 + (A.nodes.length + V.nodes.length) ≤ t := by
    rw [←duoSize r.payload,eq.size]
    exact ok.1
  obtain ⟨ys,play,len,each⟩ := replayDouble r a v ok.2.2 (fun U m =>
    ⟨all U m,fun hit => ok.2.1 U m (ProfileTrees.law.trans eq.2 hit)⟩)
  have count : (cash w A V).length = 6 := rfl
  have tail : TreeLegal (t+(t-7)+(cash w A V).length) ys := relax play (by omega)
  have joined := DecimalExchange.join
    (relax (cashPlay r.payload a v fit) (by omega : t+4 ≤ t+(t-7)))
    tail (by
      intro U m R n e
      obtain ⟨k,D,j,rfl,many,sub,_⟩ := cashMember m a
      obtain ⟨i,_,rfl,_⟩ := each R n
      exact Item.block r.payload a v i many (by
        rw [shieldSize]
        have := EChain.mono sub
        omega) sub (raised v j).2.1 ((NativeBranches.exact ..).mpr e))
  refine ⟨cash w A V ++ ys,joined,by rw [List.length_append,count,len],?_⟩
  intro U m
  rcases List.mem_append.mp m with b|b
  · obtain ⟨k,D,j,rfl,_,_,d⟩ := cashMember b a
    exact duoValid r (shieldClean _ d) (raised v j).1
  obtain ⟨i,_,rfl,_⟩ := each U b
  exact Item.valid r a v i

#print axioms funded
end TreeThree.MarkedNext
