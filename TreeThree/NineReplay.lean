import TreeThree.NineOrder

/-! Replace a ninth tree entering G(z,A,G) by a twelve-move prefix.
The tree used as the comparison target need not fit the ninth budget. -/
namespace TreeThree.Nine
open NativeBranches FundingShapes EJ
open TreeResearch GlobalExchange
open Small (E hit)
open DModel (raw view)

variable {p Y T : Small.Bi} {A w M : Bi} {xs : List Small.Bi} {t : Nat}

theorem replay (r : Shift.Order p Y w) (k : Marker M) (a : Enters A M)
    (ok : TreeLegal t xs) (all : ∀ T ∈ xs, Remain p Y w A T) :
    ∃ ys, TreeLegal (t+11) ys ∧ ys.length = xs.length ∧
      ∀ U ∈ ys, ∃ (i : Form w M) (T : Small.Bi), U = real i.out ∧ T ∈ xs ∧
        Same i.old (raw (view T)) := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    have h := all T (.head _)
    obtain ⟨i,e⟩ := classify r a h
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    refine ⟨real i.out::ys,⟨?_,?_,leg⟩,by simp [len],?_⟩
    · have le := EChain.mono e.1
      rw [DModel.size h.1.1.1.1.1.1] at le
      exact (fee r.payload k i).trans (Nat.add_le_add_right (le.trans ok.1) _)
    · intro U m cmp
      obtain ⟨j,P,rfl,mem,f⟩ := each U m
      have d := reflect r.payload k (i:=i) (j:=j) ((NativeBranches.exact ..).mpr cmp)
      have sub := (NativeBranches.exact ..).mp (into e.2 (into d f.1))
      exact ok.2.1 P mem (ProfileTrees.law.trans (DModel.original h.1.1.1.1.1.1).1
        (ProfileTrees.law.trans sub (DModel.original (all P (.tail _ mem)).1.1.1.1.1.1).2))
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨i,T,rfl,.head _,e⟩
    obtain ⟨j,P,u,mem,f⟩ := each U m
    exact ⟨j,P,u,.tail _ mem,f⟩

theorem margin (r : Shift.Order p Y w) (c : Shift.Clean A) (sz : A.nodes.length ≤ 4) :
    12 + peak 10 (Remain p Y w A) ≤ peak 9 (Allowed p Y w) := by
  obtain ⟨M,k,a⟩ := make c sz
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 10 (Remain p Y w A)).1
  let pre := (NinePrefix.front (unary B w)).map real
  have before : TreeLegal 9 pre := NinePrefix.play r.payload
  obtain ⟨ys,leg,eq,each⟩ := replay r k a ok all
  have post : TreeLegal (9+pre.length) ys := leg
  have joined := DecimalExchange.join before post (by
    intro U m V n cmp
    obtain ⟨A,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,T,rfl,_,_⟩ := each V n
    exact separate r.payload k i h ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 9 (Allowed p Y w)).2 _ joined (by
    intro T m
    rcases List.mem_append.mp m with l|v
    · obtain ⟨U,f,rfl⟩ := List.mem_map.mp l
      exact NinePrefix.valid r f
    obtain ⟨i,_,rfl,_⟩ := each T v
    exact valid r k i)
  rw [List.length_append,eq,len] at cap
  exact cap

theorem skip (r : Shift.Order p Y w) (c : Shift.Clean A) (sz : A.nodes.length ≤ 4)
    (opt : Phase.Best 9 (Allowed p Y w) (T::xs)) :
    ¬ E T (real (EightFour.two (unary B w) A)) := by
  intro e
  have cap := (peakSpec 10 (Remain p Y w A)).2 xs opt.1.2.2 fun U m =>
    ⟨opt.2.1 _ (.tail _ m),fun cmp => opt.1.2.1 U m (ProfileTrees.law.trans e cmp)⟩
  have len : (T::xs).length = peak 9 (Allowed p Y w) := opt.2.2
  rw [List.length_cons] at len
  have := margin r c sz
  omega

theorem skipOne (r : Shift.Order p Y w) (c : Shift.Clean A) (sz : A.nodes.length ≤ 4)
    (opt : Phase.Best 9 (Allowed p Y w) (T::xs)) :
    ¬ E T (real (T5.pair (unary B w) A)) := by
  intro e
  apply skip r c sz opt
  refine ProfileTrees.law.trans e ((NativeBranches.exact ..).mp ?_)
  apply MixedOrder.frameEnter
  exact ⟨fun _ => 0, fun i j _ => Subsingleton.elim _ _,fun _ => EChain.self _⟩

#print axioms replay
#print axioms margin
#print axioms skip
#print axioms skipOne
end TreeThree.Nine
