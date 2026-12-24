import TreeThree.EightOrder

/-! Replacing turns five through eight by ten preliminary moves
creates precisely the six units needed for the complete replay. -/
namespace TreeThree.Eight
open NativeBranches FundingShapes EJ
open TreeResearch GlobalExchange
open T5 (Setup Good pair)
open Small (E hit)
open OpeningAD (first second)
open ShiftReplay (Moves)
open DModel (raw view)

variable {p q Y T : Small.Bi} {w K a y : Bi} {xs : List Small.Bi} {t : Nat}

theorem replay (s : Setup p q a (unary B w) y) (r : Shift.Order p Y w)
    (sz : K.nodes.length = 3) (ok : TreeLegal t xs) (all : ∀ T ∈ xs, Remain p Y w K T) :
    ∃ ys, TreeLegal (t+6) ys ∧ ys.length = xs.length ∧
      ∀ U ∈ ys, ∃ (i : Item w K) (T : Small.Bi), U = real i.after ∧ T ∈ xs ∧
        Same i.before (raw (view T)) := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    have h := all T (.head _)
    obtain ⟨i,e⟩ := classify r h
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    refine ⟨real i.after::ys,⟨?_,?_,?_⟩,by simp [len],?_⟩
    · have le := EChain.mono e.1
      rw [DModel.size h.1.1.1.1.1] at le
      exact (fee sz s.size i).trans (Nat.add_le_add_right (le.trans ok.1) _)
    · intro U m cmp
      obtain ⟨j,P,rfl,mem,f⟩ := each U m
      have d := reflect s r.payload sz (i:=i) (j:=j) ((NativeBranches.exact ..).mpr cmp)
      have sub := (NativeBranches.exact ..).mp (into e.2 (into d f.1))
      exact ok.2.1 P mem (ProfileTrees.law.trans (DModel.original h.1.1.1.1.1).1
        (ProfileTrees.law.trans sub (DModel.original (all P (.tail _ mem)).1.1.1.1.1).2))
    · rw [show t+6+1=t+1+6 by omega]
      exact leg
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨i,T,rfl,.head _,e⟩
    obtain ⟨j,P,u,mem,f⟩ := each U m
    exact ⟨j,P,u,.tail _ mem,f⟩

theorem gain (s : Setup p q a (unary B w) y) (r : Shift.Order p Y w)
    (rev : E p (real (unary B a))) (sz : K.nodes.length = 3)
    (f : ¬ Enters first K) (g : ¬ Enters second K)
    (ok : TreeLegal 9 xs) (all : ∀ T ∈ xs, Remain p Y w K T) :
    10 + xs.length ≤ DFour.residual p := by
  have hk : Good a K := by
    refine ⟨f,g,?_⟩
    intro e
    have le := s.forbidden.trans (EChain.mono e)
    omega
  let pre := (T5Wide.front (unary B w) y).map real
  have before : TreeLegal 5 pre :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) (T5Wide.play s)
  obtain ⟨ys,leg,len,each⟩ := replay s r sz ok all
  have post : TreeLegal (5+pre.length) ys := leg
  have joined := DecimalExchange.join before post (by
    intro U m V n cmp
    obtain ⟨A,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,T,rfl,_,_⟩ := each V n
    exact separate s r.payload sz i h ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 5 (DGoal.Eligible p)).2 _ joined (by
    intro T m
    rcases List.mem_append.mp m with l|u
    · obtain ⟨U,k,rfl⟩ := List.mem_map.mp l
      obtain ⟨a,b,_⟩ := T5Wide.casesFront s k
      exact (T5.readyAt s a b).1
    obtain ⟨i,V,rfl,mem,e⟩ := each T u
    exact eligible s hk i (down (SixCode.pull rev (all V mem).1.1.1.1) e.1))
  rw [List.length_append,len] at cap
  exact cap

theorem margin (r : Shift.Order p Y w) (sz : K.nodes.length = 3)
    (f : ¬ Enters first K) (g : ¬ Enters second K) :
    7 + peak 9 (Remain p Y w K) ≤ peak 8 (Moves p Y w) := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 9 (Remain p Y w K)).1
  have more : 10 + xs.length ≤ DFour.residual p := by
    rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · refine gain T5.chain (.inl ⟨rfl,rfl,rfl⟩) ?_ sz f g ok all
      rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
    refine gain T5.stars (.inr ⟨rfl,rfl,rfl⟩) ?_ sz f g ok all
    rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
  rw [len,Seventh.exactResidual r.row] at more
  change 10 + _ ≤ 3 + peak 8 (Moves p Y w) at more
  omega

theorem skip (r : Shift.Order p Y w) (opt : Phase.Best 8 (Moves p Y w) (T::xs))
    (K : Bi) (sz : K.nodes.length = 3) (f : ¬ Enters first K) (g : ¬ Enters second K) :
    ¬ E T (real (pair (unary B w) K)) := by
  intro e
  have cap := (peakSpec 9 (Remain p Y w K)).2 xs opt.1.2.2 fun U m =>
    ⟨opt.2.1 _ (.tail _ m),fun cmp => opt.1.2.1 U m (ProfileTrees.law.trans e cmp)⟩
  have len : (T::xs).length = peak 8 (Moves p Y w) := opt.2.2
  rw [List.length_cons] at len
  have := margin r sz f g
  omega

#print axioms replay
#print axioms gain
#print axioms margin
#print axioms skip
end TreeThree.Eight
