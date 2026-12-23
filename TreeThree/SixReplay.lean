import TreeThree.SixCode

/-! Replacing the fifth through sixth moves by ten known moves
buys eight turns. Seven are enough to store every continuation that
avoids the marked two-arm tree G(z,01). -/
namespace TreeThree.SixReplay
open TreeResearch GlobalExchange
open NativeBranches FundingShapes
open Small (E hit)
open DModel (view raw)
open DGoal (Eligible F L)
open EChain (tag)
open T5 (Setup pair)
open SixCode (body Allowed)
open EJPrelude (M blocker)

noncomputable def code (z : Bi) (T : Small.Bi) := real (body z (view T))

variable {p q S T Y : Small.Bi} {a w y z : Bi} {k : Fin 2} {t d : Nat} {xs : List Small.Bi}

theorem reflect (step : Fifth.Follow p Y) (sz : (unary B w).nodes.length = 4)
    (le : Enters (tag 2) (unary B w)) (h : Allowed p Y (unary B w) S)
    (j : Allowed p Y (unary B w) T) (cmp : E (code (unary B w) S) (code (unary B w) T)) :
    E S T := by
  have e := SixCode.recover sz le (SixCode.ready h step sz) (SixCode.ready j step sz)
    ((NativeBranches.exact ..).mpr cmp)
  exact ProfileTrees.law.trans (DModel.original h.1.1.1).1
    (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) (DModel.original j.1.1.1).2)

theorem replay (step : Fifth.Follow p Y) (sz : (unary B w).nodes.length = 4)
    (le : Enters (tag 2) (unary B w)) (time : t+7 ≤ d)
    (ok : TreeLegal t xs) (all : ∀ T ∈ xs, Allowed p Y (unary B w) T) :
    TreeLegal d (xs.map (code (unary B w))) := by
  induction xs generalizing t d with
  | nil => trivial
  | cons T xs ih =>
    have first := all T (.head _)
    have post : ∀ U ∈ xs, Allowed p Y (unary B w) U := fun U h => all U (.tail _ h)
    refine ⟨?_,?_,ih (t:=t+1) (d:=d+1) (by omega) ok.2.2 post⟩
    · apply (SixCode.size sz (view T)).trans
      rw [DModel.size first.1.1.1]
      exact (Nat.add_le_add_right ok.1 7).trans time
    intro U h cmp
    obtain ⟨V,m,rfl⟩ := List.mem_map.mp h
    exact ok.2.1 _ m (reflect step sz le first (post _ m) cmp)

theorem gain (s : Setup p q a (unary B w) y) (step : Fifth.Follow p Y)
    (rev : E p (real (unary B a))) (le : Enters (tag 2) (unary B w))
    (time : t ≤ 8) (ok : TreeLegal t xs) (all : ∀ T ∈ xs, Allowed p Y (unary B w) T) :
    9 + xs.length ≤ Fifth.value hit p Y := by
  let z := unary B w
  let pre := (T5Wide.front z y).map real
  have before : TreeLegal 5 pre :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) (T5Wide.play s)
  have post : TreeLegal (5+pre.length) (xs.map (code z)) :=
    replay step s.size le (show t+7 ≤ 15 by omega) ok all
  have joined := DecimalExchange.join before post (by
    intro U m V n cmp
    obtain ⟨A,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨T,k,rfl⟩ := List.mem_map.mp n
    exact SixCode.separate (x:=view T) s le h ((NativeBranches.exact ..).mpr cmp))
  have cap := (peakSpec 5 (Eligible p)).2 _ joined (by
    intro X m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨U,k,rfl⟩ := List.mem_map.mp l
      obtain ⟨g,e,_⟩ := T5Wide.casesFront s k
      exact (T5.readyAt s g e).1
    obtain ⟨T,k,rfl⟩ := List.mem_map.mp r
    exact SixCode.good s (SixCode.pull rev (all T k).1.1))
  change _ ≤ DFour.residual p at cap
  rw [List.length_append,List.length_map,List.length_map,Fifth.exactResidual step] at cap
  change 10 + xs.length ≤ _ at cap
  omega

def Improves (p Y : Small.Bi) (z : Bi) :=
  ∀ {t : Nat} {xs : List Small.Bi}, t ≤ 8 → TreeLegal t xs →
    (∀ T ∈ xs, Allowed p Y z T) → 9 + xs.length ≤ Fifth.value hit p Y

theorem both : Improves F Fifth.chain5 (M 2) ∧ Improves L Fifth.stars5 blocker := by
  constructor
  · intro t xs
    refine gain T5.chain (.inl ⟨rfl,rfl⟩) ?_ ?_
    · rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
    exact EChain.tagMono (by decide : 2 ≤ 3)
  intro t xs
  refine gain T5.stars (.inr ⟨rfl,rfl⟩) ?_ ?_
  · rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
  apply (NativeBranches.exact ..).mpr
  rw [←Patterns.realize_eq,←Patterns.realize_eq]
  exact Alphabet.fits_iff.mp (by decide +kernel)

theorem branch (z : Bi) (k : Fin 2) : E (SixGoal.branch z k) (real (pair z (tag 1))) := by
  apply (NativeBranches.exact ..).mp
  apply (constructorLaw ..).mpr
  refine .inl ⟨rfl,id,fun _ _ h => h,?_⟩
  intro i
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact EChain.self _
  exact SixThin.leafTag k

theorem margin (h : Improves p Y z) (k : Fin 2) :
    9 + SixGoal.cost p Y z k ≤ Fifth.value hit p Y := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 7 (SixGoal.allowed p Y z k)).1
  change xs.length = SixGoal.cost p Y z k at len
  rw [←len]
  exact h (by decide : 7 ≤ 8) ok fun T m =>
    ⟨(all T m).1,fun e => (all T m).2 (ProfileTrees.law.trans (branch z k) e)⟩

theorem excludes (h : Improves p Y z) : SixGoal.Exclude p Y z := by
  intro k
  have := margin h k
  omega

theorem strict : SixGoal.Exclude F Fifth.chain5 (M 2) ∧ SixGoal.Exclude L Fifth.stars5 blocker :=
  ⟨excludes both.1,excludes both.2⟩

theorem seventh (h : Improves p Y z) {U X : Small.Bi}
    (best : Phase.Best 6 (Fifth.allowed hit p Y) (U::X::xs)) :
    ¬ E X (real (pair z (tag 1))) := by
  intro into
  have gain := h (by decide : 8 ≤ 8) best.1.2.2.2.2 (by
    intro T m
    exact ⟨best.2.1 _ (.tail _ (.tail _ m)),fun e =>
      best.1.2.2.2.1 _ m (ProfileTrees.law.trans into e)⟩)
  have len : (U::X::xs).length = Fifth.value hit p Y := best.2.2
  simp only [List.length_cons] at len
  omega

#print axioms both
#print axioms strict
#print axioms seventh
end TreeThree.SixReplay
