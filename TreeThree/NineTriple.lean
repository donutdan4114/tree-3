import TreeThree.NineTriplePrefix

/-! Replacing the ninth move GG,G,G with three legal moves allows us
to replay its entire suffix two turns later, gaining two moves. -/
namespace TreeThree.NineTriple
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open Small (E)
open DModel (raw view)
open Nine (Allowed)

variable {p Y T : Small.Bi} {w : Bi} {xs : List Small.Bi} {t : Nat}

theorem replay (r : Shift.Order p Y w) (ok : TreeLegal t xs) (all : ∀ T ∈ xs, Remain p Y w T) :
    ∃ ys, TreeLegal (t+2) ys ∧ ys.length = xs.length ∧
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
    3 + peak 10 (Remain p Y w) ≤ peak 9 (Allowed p Y w) := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 10 (Remain p Y w)).1
  obtain ⟨ys,leg,eq,each⟩ := replay r ok all
  have post : TreeLegal (9+((front (unary B w)).map real).length) ys := leg
  have joined := DecimalExchange.join (play r.payload) post (by
    intro U m V n cmp
    obtain ⟨A,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,_,rfl,_⟩ := each V n
    exact frontFree r.payload h i ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 9 (Allowed p Y w)).2 _ joined (by
    intro U m
    rcases List.mem_append.mp m with l|u
    · obtain ⟨V,k,rfl⟩ := List.mem_map.mp l
      exact frontValid r k
    obtain ⟨i,_,rfl,_⟩ := each U u
    exact valid r i)
  rw [List.length_append,eq,len] at cap
  exact cap

theorem skip (r : Shift.Order p Y w) (opt : Phase.Best 9 (Allowed p Y w) (T::xs)) :
    ¬ E T (real (NineCover.shape (unary B w) .gg_g_g)) := by
  intro e
  have cap := (peakSpec 10 (Remain p Y w)).2 xs opt.1.2.2 fun U m =>
    ⟨opt.2.1 _ (.tail _ m),fun cmp => opt.1.2.1 U m (ProfileTrees.law.trans e cmp)⟩
  have len : (T::xs).length = peak 9 (Allowed p Y w) := opt.2.2
  rw [List.length_cons] at len
  have := improve r
  omega

#print axioms classify
#print axioms reflect
#print axioms replay
#print axioms improve
#print axioms skip
end TreeThree.NineTriple
