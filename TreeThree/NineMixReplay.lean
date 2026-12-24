import TreeThree.NineMixOrder
import TreeThree.NineCoverStats
import TreeThree.NinePackOrder

/-! A ten-tree prefix can replace any ninth tree below the common
target. This includes five of the eight remaining alternatives. -/
namespace TreeThree.NineMix
open NativeBranches FundingShapes EJ
open TreeResearch GlobalExchange
open Nine (Allowed)
open NineCover (Candidate shape)
open DPrelude (green)
open Small (E hit)
open DModel (raw view)

variable {p Y T : Small.Bi} {w z : Bi} {xs : List Small.Bi} {t : Nat}

theorem replay (r : Shift.Order p Y w)
    (ok : TreeLegal t xs) (all : ∀ T ∈ xs, Remain p Y w T) :
    ∃ ys, TreeLegal (t+9) ys ∧ ys.length = xs.length ∧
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
      exact (fee i).trans (Nat.add_le_add_right (le.trans ok.1) _)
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

theorem margin (r : Shift.Order p Y w) :
    10 + peak 10 (Remain p Y w) ≤ peak 9 (Allowed p Y w) := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 10 (Remain p Y w)).1
  let pre := (NinePurePrefix.front (unary B w)).map real
  have before : TreeLegal 9 pre := NinePurePrefix.play r.payload
  obtain ⟨ys,leg,eq,each⟩ := replay r ok all
  have post : TreeLegal (9+pre.length) ys := leg
  have joined := DecimalExchange.join before post (by
    intro U m V n cmp
    obtain ⟨A,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,T,rfl,_,_⟩ := each V n
    exact separate r.payload i h ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 9 (Allowed p Y w)).2 _ joined (by
    intro T m
    rcases List.mem_append.mp m with l|v
    · obtain ⟨U,f,rfl⟩ := List.mem_map.mp l
      exact NinePurePrefix.valid r f
    obtain ⟨i,_,rfl,_⟩ := each T v
    exact valid r i)
  rw [List.length_append,eq,len] at cap
  exact cap

theorem skip (r : Shift.Order p Y w)
    (opt : Phase.Best 9 (Allowed p Y w) (T::xs)) :
    ¬ E T (real (target (unary B w))) := by
  intro e
  have cap := (peakSpec 10 (Remain p Y w)).2 xs opt.1.2.2 fun U m =>
    ⟨opt.2.1 _ (.tail _ m),fun cmp => opt.1.2.1 U m (ProfileTrees.law.trans e cmp)⟩
  have len : (T::xs).length = peak 9 (Allowed p Y w) := opt.2.2
  rw [List.length_cons] at len
  have := margin r
  omega

theorem five (z : Bi) (u : Candidate) (a : u ≠ .twin) (b : u ≠ .gg_g_g) (c : u ≠ .gggg) :
    Enters (shape z u) (target z) := by
  have bg : Enters (unary B (leaf C)) key := SevenArms.up _
  have g : Enters (leaf C) (unary B (leaf C)) :=
    (constructorLaw ..).mpr (.inr ⟨0,EChain.self _⟩)
  have gb : Enters (unary C (leaf B)) key := Nine.Pack.rise (hasRoot _)
  have gg : Enters (green 1) key := Nine.Pack.rise g
  have f : Enters T5.forkTop guardTree := SevenArms.up _
  have t : Enters (green 2) guardTree :=
    Nine.Pack.rise (NineCover.greenEdge (Shift.Payload.clear (w:=T5.forkTop) (.inr rfl)) (by decide))
  have h : Enters (green 1) guardTree := NineCover.greenEdge guardClear (by decide)
  have mk {X Y} (left : Enters X key) (right : Enters Y guardTree) :
      Enters (T5.frame z (EightCover.two X Y)) (target z) :=
    blueEnter _ left ⟨id,Function.injective_id,fun _ => right⟩
  cases u with
  | twin => exact (a rfl).elim
  | gg_g_g => exact (b rfl).elim
  | gggg => exact (c rfl).elim
  | b_chain => exact mk (into (hasRoot _) bg) t
  | b_fork => exact mk (into (hasRoot _) bg) f
  | bg_gg => exact mk bg h
  | gb_gg => exact mk gb h
  | gg_gg => exact mk gg h

#print axioms replay
#print axioms margin
#print axioms skip
#print axioms five
end TreeThree.NineMix
