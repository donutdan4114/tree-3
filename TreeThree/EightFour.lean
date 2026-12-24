import TreeThree.EightFourOrder
import TreeThree.EightMulti
import TreeThree.Eighth

/-! Three moves admit a common four-turn improvement. Replace the
chosen turn by five legal trees and replay the entire old remainder. -/
namespace TreeThree.EightFour
open NativeBranches FundingShapes EJ
open TreeResearch GlobalExchange
open ShiftReplay (Moves)
open EightCover (Candidate)
open Eight (Multi permit choice)
open Small (E hit)
open DModel (raw view)

variable {p Y T : Small.Bi} {w : Bi} {xs : List Small.Bi} {t : Nat} {u : Candidate}

def Tested (u : Candidate) := u = .gb_g ∨ u = .bg_g ∨ u = .gg_g

theorem classify (r : Shift.Order p Y w) (k : Tested u) (h : permit hit p Y w u T) :
    ∃ i : Form w u, Same i.old (raw (view T)) := by
  rcases ShiftClass.classify r h.1 with ⟨clear,_⟩|⟨x,e⟩
  · exact ⟨.clean _ (DModel.mark h.1.1.1.1.1) clear,EChain.self _,EChain.self _⟩
  have no : ¬ Enters (EightCover.shape (unary B w) u) (Shift.shape w false x) := by
    intro cmp
    exact h.2 (ProfileTrees.law.trans ((NativeBranches.exact ..).mp (into cmp e.1))
      (DModel.original h.1.1.1.1.1).2)
  rcases Multi.cover r.payload k x no with f|f|⟨X,c,f⟩|f|⟨m,f⟩
  · exact ⟨.root,into f.1 e.1,into e.2 f.2⟩
  · exact ⟨.stem,into f.1 e.1,into e.2 f.2⟩
  · exact ⟨.one X c,into f.1 e.1,into e.2 f.2⟩
  · exact ⟨.twin,into f.1 e.1,into e.2 f.2⟩
  exact ⟨.many m,into f.1 e.1,into e.2 f.2⟩

theorem replay (r : Shift.Order p Y w) (k : Tested u)
    (ok : TreeLegal t xs) (all : ∀ T ∈ xs, permit hit p Y w u T) :
    ∃ ys, TreeLegal (t+4) ys ∧ ys.length = xs.length ∧
      ∀ U ∈ ys, ∃ (i : Form w u) (T : Small.Bi), U = real i.out ∧ T ∈ xs ∧
        Same i.old (raw (view T)) := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    have h := all T (.head _)
    obtain ⟨i,e⟩ := classify r k h
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    refine ⟨real i.out::ys,⟨?_,?_,leg⟩,by simp [len],?_⟩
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

theorem margin (r : Shift.Order p Y w) (k : Tested u) :
    5 + peak 9 (permit hit p Y w u) ≤ peak 8 (Moves p Y w) := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 9 (permit hit p Y w u)).1
  let pre := (EightPrefix.front (unary B w)).map real
  have before : TreeLegal 8 pre := EightPrefix.play r.payload.size
  obtain ⟨ys,leg,eq,each⟩ := replay r k ok all
  have post : TreeLegal (8+pre.length) ys := leg
  have joined := DecimalExchange.join before post (by
    intro U m V n cmp
    obtain ⟨A,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,T,rfl,_,_⟩ := each V n
    exact separate r.payload i h ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 8 (Moves p Y w)).2 _ joined (by
    intro T m
    rcases List.mem_append.mp m with l|v
    · obtain ⟨U,f,rfl⟩ := List.mem_map.mp l
      exact EightPrefix.valid r f
    obtain ⟨i,_,rfl,_⟩ := each T v
    exact valid r i)
  rw [List.length_append,eq,len] at cap
  exact cap

theorem skip (r : Shift.Order p Y w) (k : Tested u)
    (opt : Phase.Best 8 (Moves p Y w) (T::xs)) :
    ¬ E T (Eight.choice (unary B w) u) := by
  intro e
  have cap := (peakSpec 9 (Eight.permit hit p Y w u)).2 xs opt.1.2.2 fun U m =>
    ⟨opt.2.1 _ (.tail _ m),fun cmp => opt.1.2.1 U m (ProfileTrees.law.trans e cmp)⟩
  have len : (T::xs).length = peak 8 (Moves p Y w) := opt.2.2
  rw [List.length_cons] at len
  have := margin r k
  omega

#print axioms classify
#print axioms replay
#print axioms margin
#print axioms skip
end TreeThree.EightFour
