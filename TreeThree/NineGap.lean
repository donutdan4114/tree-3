import TreeThree.NineCover
import TreeThree.NineReplay
import TreeThree.NineMixReplay
import TreeThree.NineTriple
import TreeThree.NineQuad

/-! Any full marked ninth move other than two copies of z loses
at least two blue-containing turns, separately in either row. -/
namespace TreeThree.Nine
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open Small (E hit)
open NineCover (Candidate shape)
open Phase (Best)
open MixedOrder (frameEnter)
open Opening (Game)

variable {p Y T U : Small.Bi} {w z : Bi} {xs : List Small.Bi} {u : Candidate}

noncomputable def choice (z : Bi) (u : Candidate) := real (shape z u)

def after (p Y : Small.Bi) (w : Bi) (T V : Small.Bi) :=
  Allowed p Y w V ∧ ¬ E T V

def permit (A : Game) (p Y : Small.Bi) (w : Bi) (u : Candidate) (V : Small.Bi) :=
  Eight.permit A p Y w .bgg V ∧ ¬ E (choice (unary B w) u) V

theorem compare (e : E T U) :
    peak 10 (after p Y w T) ≤ peak 10 (after p Y w U) := by
  obtain ⟨ts,play,h,len⟩ := (peakSpec 10 (after p Y w T)).1
  rw [←len]
  exact (peakSpec 10 _).2 _ play fun V m =>
    ⟨(h V m).1,fun d => (h V m).2 (ProfileTrees.law.trans e d)⟩

theorem gap (r : Shift.Order p Y w) (ok : Allowed p Y w T) (has : E (real (unary B w)) T)
    (sz : T.n = 9) :
    (E T (choice (unary B w) .twin) ∧ E (choice (unary B w) .twin) T) ∨
    3 + peak 10 (after p Y w T) ≤ peak 9 (Allowed p Y w) := by
  by_cases close : 3 + peak 10 (after p Y w T) ≤ peak 9 (Allowed p Y w)
  · exact .inr close
  have free {V : Small.Bi} (cap : 3 + peak 10 (after p Y w V) ≤ peak 9 (Allowed p Y w)) :
      ¬ E T V := fun e => close ((Nat.add_le_add_left (compare e) 3).trans cap)
  have miss {X : Bi} (c : Shift.Clean X) (k : X.nodes.length ≤ 4) :
      ¬ E T (real (EightFour.two (unary B w) X)) :=
    free ((Nat.add_le_add_right (by decide : 3 ≤ 12) _).trans (margin r c k))
  obtain ⟨u,e,f⟩ := NineCover.cover r ok has sz (by
    intro X c k h
    apply miss c k.le
    refine ProfileTrees.law.trans h ((NativeBranches.exact ..).mp ?_)
    apply frameEnter
    exact ⟨fun _ => 0, fun i j _ => Subsingleton.elim _ _,fun _ => EChain.self _⟩)
    (fun c k => miss c (by omega))
  by_cases a : u = .twin
  · subst u
    exact .inl ⟨e,f⟩
  by_cases b : u = .gg_g_g
  · subst u
    exact (free (V:=choice (unary B w) .gg_g_g) (NineTriple.improve r) e).elim
  by_cases c : u = .gggg
  · subst u
    exact (free (V:=choice (unary B w) .gggg) (NineQuad.margin r) e).elim
  have sub := (NativeBranches.exact ..).mp (NineMix.five (unary B w) u a b c)
  exact (free (V:=real (NineMix.target (unary B w)))
    ((Nat.add_le_add_right (by decide : 3 ≤ 10) _).trans (NineMix.margin r))
    (ProfileTrees.law.trans e sub)).elim

theorem first (r : Shift.Order p Y w) (opt : Best 9 (Allowed p Y w) (T::xs)) :
    E T (choice (unary B w) .twin) ∧ E (choice (unary B w) .twin) T := by
  obtain ⟨h,sz⟩ := NineTime.first r opt
  rcases gap r (opt.2.1 _ (.head _)) h sz with e|cap
  · exact e
  have le := (peakSpec 10 (after p Y w T)).2 _ opt.1.2.2 fun V m =>
    ⟨opt.2.1 _ (.tail _ m),opt.1.2.1 _ m⟩
  have len := opt.2.2
  rw [List.length_cons] at len
  omega

#print axioms gap
#print axioms first
end TreeThree.Nine
