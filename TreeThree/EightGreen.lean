import TreeThree.EightGreenClass
import TreeThree.Eighth

/-! The residual after the blue and two green leaves strictly exceeds
the residual after the three green leaves. Play four green leaves on
turn nine, then use the one-vertex allowance to replay the old suffix. -/
namespace TreeThree.EightGreen
open NativeBranches FundingShapes EJ
open TreeResearch GlobalExchange
open MixedOrder (main frameMatch larger)
open T5 (frame)
open ShiftReplay (Moves)
open Small (E hit)
open DModel (raw view)

variable {p Y T : Small.Bi} {w : Bi} {xs : List Small.Bi} {t : Nat}

theorem replay (r : Shift.Order p Y w) (ok : TreeLegal t xs) (all : ∀ T ∈ xs, Remain p Y w T) :
    ∃ ys, TreeLegal (t+1) ys ∧ ys.length = xs.length ∧
      ∀ U ∈ ys, ∃ (i : Item w) (T : Small.Bi), U = real i.after ∧ T ∈ xs ∧
        Same i.before (raw (view T)) := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    have h := all T (.head _)
    obtain ⟨i,e⟩ := classify r h
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    refine ⟨real i.after::ys,⟨?_,?_,leg⟩,by simp [len],?_⟩
    · have le := EChain.mono e.1
      rw [DModel.size h.1.1.1.1.1] at le
      exact (fee r.payload i).trans (Nat.add_le_add_right (le.trans ok.1) _)
    · intro U m cmp
      obtain ⟨j,P,rfl,mem,f⟩ := each U m
      have d := reflect r.payload (i:=i) (j:=j) ((NativeBranches.exact ..).mpr cmp)
      have sub := (NativeBranches.exact ..).mp (into e.2 (into d f.1))
      exact ok.2.1 P mem (ProfileTrees.law.trans (DModel.original h.1.1.1.1.1).1
        (ProfileTrees.law.trans sub (DModel.original (all P (.tail _ mem)).1.1.1.1.1).2))
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨i,T,rfl,.head _,e⟩
    obtain ⟨j,P,u,mem,f⟩ := each U m
    exact ⟨j,P,u,.tail _ mem,f⟩

theorem separate {n : Nat} {a : Fin n → Bi} (hw : Shift.Payload w) (i : Item w) (large : 3 ≤ n)
    (extra : 4 ≤ n ∨ ∃ j, Has (a j)) :
    ¬ Enters (frame (unary B w) a) i.after := by
  intro e
  cases i with
  | low _ _ c => exact (ShiftGood.unitClean c).avoid hw (into (main _) e)
  | bare => exact larger hw.size _ e
  | short _ le lim =>
    have : 3 ≤ 2 := large.trans ((shortMatch hw.size lim e).le.trans le)
    contradiction
  | triple _ clear =>
    have fit := frameMatch hw.size (noTag (greenArms clear)) e
    rcases extra with big|⟨j,h⟩
    · have : 4 ≤ 3 := big.trans fit.le
      contradiction
    obtain ⟨f,_,sub⟩ := fit
    exact greenArms clear (f j) (into h (sub j))

theorem avoid (hw : Shift.Payload w) (i : Item w) :
    ¬ E (Eight.choice (unary B w) .bgg) (real i.after) :=
  fun cmp => separate (a:=EightCover.three (leaf B)) hw i (by decide)
    (.inr ⟨0,EChain.self _⟩) ((NativeBranches.exact ..).mpr cmp)

theorem improve (r : Shift.Order p Y w) :
    1 + peak 9 (Eight.permit hit p Y w .ggg) ≤ peak 9 (Eight.permit hit p Y w .bgg) := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 9 (Eight.permit hit p Y w .ggg)).1
  obtain ⟨ys,legal,eq,each⟩ := replay r ok all
  let a := fun _ : Fin 4 => leaf C
  let t := frame (unary B w) a
  have clear (i) : ¬ Has (a i) := EJ.noGreen
  have first : Eight.permit hit p Y w .bgg (real t) := by
    refine ⟨plainValid r clear,?_⟩
    intro cmp
    have sub : Enters (frame (unary B w) (EightCover.three (leaf B))) t :=
      (NativeBranches.exact ..).mpr cmp
    obtain ⟨f,_,sub⟩ := frameMatch r.payload.size (noTag clear) sub
    exact clear (f 0) (sub 0)
  have good : TreeLegal 9 (real t :: ys) := by
    refine ⟨?_,?_,legal⟩
    · change (frame (unary B w) a).nodes.length ≤ 9
      rw [T5.frameSize r.payload.size]
      decide
    intro U m cmp
    obtain ⟨i,_,rfl,_⟩ := each U m
    exact separate (a:=a) r.payload i (by decide) (.inl (by decide))
      ((NativeBranches.exact ..).mpr cmp)
  have le := (peakSpec 9 (Eight.permit hit p Y w .bgg)).2 _ good (by
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact first
    obtain ⟨i,_,rfl,_⟩ := each U m
    exact ⟨valid r i,avoid r.payload i⟩)
  rw [List.length_cons,eq,len,Nat.add_comm] at le
  exact le

theorem margin (r : Shift.Order p Y w) :
    2 + peak 9 (Eight.permit hit p Y w .ggg) ≤ peak 8 (Moves p Y w) := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 9 (Eight.permit hit p Y w .bgg)).1
  obtain ⟨valid,size⟩ := Eight.valid r .bgg ⟨by decide,by decide⟩
  have good : TreeLegal 8 (Eight.choice (unary B w) .bgg :: xs) :=
    ⟨size.le,fun U m => (all U m).2,ok⟩
  have le := (peakSpec 8 (Moves p Y w)).2 _ good (by
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact valid
    exact (all U m).1)
  rw [List.length_cons,len] at le
  have := improve r
  omega

theorem skip (r : Shift.Order p Y w) (opt : Phase.Best 8 (Moves p Y w) (T::xs)) :
    ¬ E T (Eight.choice (unary B w) .ggg) := by
  intro e
  have cap := (peakSpec 9 (Eight.permit hit p Y w .ggg)).2 xs opt.1.2.2 fun U m =>
    ⟨opt.2.1 _ (.tail _ m),fun cmp => opt.1.2.1 U m (ProfileTrees.law.trans e cmp)⟩
  have len : (T::xs).length = peak 8 (Moves p Y w) := opt.2.2
  rw [List.length_cons] at len
  have := margin r
  omega

#print axioms reflect
#print axioms classify
#print axioms replay
#print axioms improve
#print axioms margin
#print axioms skip
end TreeThree.EightGreen
