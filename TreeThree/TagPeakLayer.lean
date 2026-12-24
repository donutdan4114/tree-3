import TreeThree.TagExactFinal

/-! In an insertion-maximal schedule, every ready move sees exactly
the omitted part of the next cost layer. -/
namespace TreeThree.Profile
open scoped Classical
variable {α : Type} {R : α → α → Prop} {w : α → Nat} {xs : List α} {s : Nat}
variable {A : α → Prop} {x y z : α}

theorem Maxed.omittedNext (m : Maxed R w A s xs) (r : Law R)
    (mono : ∀ {u v}, R u v → w u ≤ w v) (a : A x) (sz : w x = s+1)
    (mem : y ∈ xs) (ready : Ready R w xs s y) :
    R y x ↔ ¬ Present R xs x := by
  constructor
  · rintro e ⟨z,hz,f,_⟩
    have := ready z hz (r.trans e f)
    have := mono f
    omega
  intro miss
  have bad : Blocked R w xs s x := Classical.byContradiction
    (fun h => m.2.2 x a ((insert r m.1).mpr ⟨miss,h⟩))
  obtain ⟨j,_,h,c⟩ := bad
  have eq : j=0 := by omega
  subst j
  have no : free R w xs s x = 0 := by simpa using c
  by_contra ne
  exact List.countP_eq_zero.mp no y mem (decide_eq_true ⟨ready,ne⟩)

theorem Maxed.above (m : Maxed R w A s xs) (r : Law R)
    (mono : ∀ {u v}, R u v → w u ≤ w v)
    (step : ∀ u v, A u → A v → R u v → w u ≤ s → s < w v →
      ∃ x, A x ∧ w x = s+1 ∧ R u x ∧ R x v)
    (mem : y ∈ xs) (ready : Ready R w xs s y) (a : A z) (high : s < w z) :
    R y z ↔ ∃ x, A x ∧ w x = s+1 ∧ ¬ Present R xs x ∧ R x z := by
  constructor
  · intro e
    obtain ⟨x,p,c,h,g⟩ := step _ _ (m.2.1 y mem) a e (ready _ mem (r.refl y)) high
    exact ⟨x,p,c,(m.omittedNext r mono p c mem ready).mp h,g⟩
  rintro ⟨x,p,c,h,g⟩
  exact r.trans ((m.omittedNext r mono p c mem ready).mpr h) g

end TreeThree.Profile

noncomputable section
namespace TreeThree.TagPeak
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail : List Trio} {t s b k n m : Nat} {P : Trio → Prop}
variable {i : Fin 3} {u : Bool}
open TrioMore (Pair Three pair triple)
open scoped Classical

theorem first (opt : Opt s P (y::xs)) (a : P x) (sz : cost x = s+1) :
    Match y x ↔ ¬ Profile.Present Match (y::xs) x := by
  apply opt.maxed.omittedNext law TrioNext.mono a sz (.head _)
  intro z mem e
  rcases List.mem_cons.mp mem with rfl|h
  · exact opt.1.1
  exact (opt.1.2.1 z h e).elim

theorem atClosure (r : Rule P b) (opt : Opt s (Live P pre) (y::xs)) (lo : b ≤ s+1)
    (stop : ¬ TagExact.Full (s+1) (Live P (pre++[y])))
    (a : Live P pre x) (sz : cost x = s+1) (q : Live P pre z) (l : cost z ≤ s) :
    Match z x := by
  have low (u) (mem : u ∈ y::xs) : cost u ≤ s := by
    rcases List.mem_cons.mp mem with rfl|h
    · exact opt.1.1
    have p := opt.2.1 u (.tail _ h)
    have v : Live P (pre++[y]) u := by
      refine ⟨p.1,?_⟩
      intro w m
      rcases List.mem_append.mp m with i|j
      · exact p.2 w i
      rw [List.mem_singleton.mp j]
      exact opt.1.2.1 u h
    by_contra! high
    obtain ⟨w,g,e,_⟩ := hits (pre:=pre++[y]) r.prune lo v high
    exact stop ⟨w,g,e⟩
  obtain ⟨u,h,e,_⟩ := opt.maxed.initial law q l
  refine law.trans e ((opt.maxed.omittedNext law TrioNext.mono a sz h
    (fun v m _ => low v m)).mpr ?_)
  rintro ⟨v,m,f,_⟩
  have := low v m
  have := TrioNext.mono f
  omega
end TreeThree.TagPeak
end
