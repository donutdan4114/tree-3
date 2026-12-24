import TreeThree.NineQuadOrder

/-! Starting with a second tag instead of four green leaves permits
two extra moves in either row. The replay keeps the old order. -/
namespace TreeThree.NineQuad
open NativeBranches FundingShapes EJ
open TreeResearch GlobalExchange
open Small (E)
open DModel (raw view)
open Nine (Allowed)

variable {p Y T : Small.Bi} {w : Bi} {xs : List Small.Bi} {t : Nat}

theorem replay (r : Shift.Order p Y w)
    (ok : TreeLegal t xs) (all : ∀ T ∈ xs, Remain p Y w .gggg T) :
    ∃ ys, TreeLegal (t+2) ys ∧ ys.length = xs.length ∧
      ∀ U ∈ ys, ∃ (i : Form w) (T : Small.Bi), U = real i.out ∧ T ∈ xs ∧
        Same i.old (raw (view T)) := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    have h := all T (.head _)
    obtain ⟨i,e⟩ := classify r h
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    refine ⟨real i.out::ys,⟨?_,?_,leg⟩,by simp [len],?_⟩
    · have le := EChain.mono e.1
      rw [DModel.size h.1.1.1.1.1.1] at le
      exact (fee r.payload i).trans (Nat.add_le_add_right (le.trans ok.1) _)
    · intro U m cmp
      obtain ⟨j,P,rfl,mem,f⟩ := each U m
      have d := reflect r.payload (i:=i) (j:=j) ((NativeBranches.exact ..).mpr cmp)
      have sub := (NativeBranches.exact ..).mp (into e.2 (into d f.1))
      exact ok.2.1 P mem (ProfileTrees.law.trans (DModel.original h.1.1.1.1.1.1).1
        (ProfileTrees.law.trans sub (DModel.original (all P (.tail _ mem)).1.1.1.1.1.1).2))
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨i,T,rfl,.head _,e⟩
    obtain ⟨j,P,u,mem,f⟩ := each U m
    exact ⟨j,P,u,.tail _ mem,f⟩

theorem improve (r : Shift.Order p Y w) :
    2 + peak 10 (Remain p Y w .gggg) ≤ peak 10 (Remain p Y w .twin) := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 10 (Remain p Y w .gggg)).1
  let pre := (front (unary B w)).map real
  have before : TreeLegal 10 pre := play r.payload
  obtain ⟨ys,leg,eq,each⟩ := replay r ok all
  have post : TreeLegal (10+pre.length) ys := leg
  have joined := DecimalExchange.join before post (by
    intro U m V n cmp
    obtain ⟨A,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,T,rfl,_,_⟩ := each V n
    exact separate r.payload i h ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 10 (Remain p Y w .twin)).2 _ joined (by
    intro T m
    rcases List.mem_append.mp m with l|v
    · obtain ⟨U,f,rfl⟩ := List.mem_map.mp l
      exact frontValid r f
    obtain ⟨i,_,rfl,_⟩ := each T v
    exact valid r i)
  rw [List.length_append,eq,len] at cap
  exact cap

theorem margin (r : Shift.Order p Y w) :
    3 + peak 10 (Remain p Y w .gggg) ≤ peak 9 (Allowed p Y w) := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 10 (Remain p Y w .twin)).1
  have good : TreeLegal 9 (real (NineCover.shape (unary B w) .twin)::xs) :=
    ⟨(NineCover.size r.payload.size .twin).le,fun U m => (all U m).2,ok⟩
  have cap := (peakSpec 9 (Allowed p Y w)).2 _ good (by
    intro U h
    rcases List.mem_cons.mp h with rfl|m
    · exact NineCover.valid r .twin
    exact (all U m).1)
  rw [List.length_cons,len] at cap
  have := improve r
  omega

theorem skip (r : Shift.Order p Y w) (opt : Phase.Best 9 (Nine.Allowed p Y w) (T::xs)) :
    ¬ Small.E T (real (NineCover.shape (unary B w) .gggg)) := by
  intro e
  have cap := (peakSpec 10 (Remain p Y w .gggg)).2 xs opt.1.2.2 fun U m =>
    ⟨opt.2.1 _ (.tail _ m),fun cmp => opt.1.2.1 U m (ProfileTrees.law.trans e cmp)⟩
  have len : (T::xs).length = peak 9 (Allowed p Y w) := opt.2.2
  rw [List.length_cons] at len
  have := margin r
  omega

#print axioms classify
#print axioms fee
#print axioms replay
#print axioms improve
#print axioms margin
#print axioms skip
end TreeThree.NineQuad
