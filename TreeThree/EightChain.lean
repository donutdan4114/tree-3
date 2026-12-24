import TreeThree.EightChainOrder
import TreeThree.EightChainClass

/-! A green chain accompanying a blue side can be replaced by two
green leaves at turn eight and a green fork on the next turn.
Replaying the entire old suffix gains one move. -/
namespace TreeThree.EightChain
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

theorem improve (r : Shift.Order p Y w) :
    1 + peak 9 (Eight.permit hit p Y w .b_gg) ≤ peak 9 (Eight.permit hit p Y w .bgg) := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 9 (Eight.permit hit p Y w .b_gg)).1
  obtain ⟨ys,legal,eq,each⟩ := replay r ok all
  obtain ⟨first,sz⟩ := splitValid r
  have good : TreeLegal 9 (real (split (unary B w)) :: ys) := by
    refine ⟨sz.le,?_,legal⟩
    intro U m cmp
    obtain ⟨i,_,rfl,_⟩ := each U m
    exact (safe r.payload i).2 ((NativeBranches.exact ..).mpr cmp)
  have le := (peakSpec 9 (Eight.permit hit p Y w .bgg)).2 _ good (by
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact first
    obtain ⟨i,_,rfl,_⟩ := each U m
    exact ⟨valid r i,fun cmp => (safe r.payload i).1 ((NativeBranches.exact ..).mpr cmp)⟩)
  rw [List.length_cons,eq,len,Nat.add_comm] at le
  exact le

theorem margin (r : Shift.Order p Y w) :
    2 + peak 9 (Eight.permit hit p Y w .b_gg) ≤ peak 8 (Moves p Y w) := by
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
    ¬ E T (Eight.choice (unary B w) .b_gg) := by
  intro e
  have cap := (peakSpec 9 (Eight.permit hit p Y w .b_gg)).2 xs opt.1.2.2 fun U m =>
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
end TreeThree.EightChain
