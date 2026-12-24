import TreeThree.NineCoverStats

/-! After excluding the clean single arms and the clean three-vertex
arms paired with one green leaf, exactly eight shapes suffice. The
exclusions themselves are explicit hypotheses. -/
namespace TreeThree.NineCover
open NativeBranches FundingShapes EJ
open T5 (frame arms)
open Shift (Clean)
open Eight.Multi (greenClean)
open DModel (raw view)
open Small (E hit)
open MixedOrder (frameEnter)
open EightCover (two three)
open DPrelude (green)

variable {z w X A : Bi} {n : Nat} {ys : Fin n → Bi}

private structure Ban (z t : Bi) : Prop where
  single : ∀ {X : Bi}, Clean X → X.nodes.length = 4 → ¬ Enters (T5.pair z X) t
  double : ∀ {X : Bi}, Clean X → X.nodes.length = 3 → ¬ Enters (EightFour.two z X) t

private theorem wide (clear : ∀ i, ¬ Has (ys i)) (le : 4 ≤ n) (z : Bi) :
    Enters (shape z .gggg) (frame z ys) := by
  apply frameEnter
  exact ⟨Fin.castLE le,fun _ _ h => Fin.ext (congrArg (Fin.val (n:=n)) h),
    fun _ => DModel.green (clear _)⟩

private theorem triple (sz : z.nodes.length = 4) {ys : Fin 3 → Bi}
    (clear : ∀ i, ¬ Has (ys i)) (cost : (frame z ys).nodes.length = 9) :
    Enters (shape z .gg_g_g) (frame z ys) := by
  have sum := weight sz cost
  simp only [List.finRange,List.map_ofFn] at sum
  simp only [List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil,Function.comp_apply,
    Nat.add_zero] at sum
  change (ys 0).nodes.length + ((ys 1).nodes.length + (ys 2).nodes.length) = 4 at sum
  obtain ⟨i,h⟩ : ∃ i, 2 ≤ (ys i).nodes.length := by
    by_contra! no
    have := no 0
    have := no 1
    have := no 2
    omega
  let σ := Equiv.swap 0 i
  have eq : σ 0 = i := Equiv.swap_apply_left ..
  apply frameEnter
  refine ⟨σ,σ.injective,?_⟩
  intro j
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
  · rw [eq]
    exact greenEdge (clear _) h
  all_goals exact DModel.green (clear _)

private theorem plain (sz : z.nodes.length = 4) (clear : ∀ i, ¬ Has (ys i))
    (cost : (frame z ys).nodes.length = 9) (ban : Ban z (frame z ys)) :
    ∃ u, Enters (shape z u) (frame z ys) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  rcases cases with rfl|rfl|rfl|rfl|high
  · have := weight sz cost
    simp at this
  · exact (ban.single (greenClean (clear 0)) (sole sz cost)
      (EightChain.oneEnter 0 (EChain.self _))).elim
  · have sum := pairMass sz cost
    have x := pos (ys 0)
    have y := pos (ys 1)
    by_cases a : (ys 0).nodes.length = 3
    · exact (ban.double (greenClean (clear 0)) a
        (twoFit (ys:=ys) (EChain.self _) (DModel.green (clear 1)) z)).elim
    by_cases b : (ys 1).nodes.length = 3
    · exact (ban.double (greenClean (clear 1)) b
        (twoSwap (ys:=ys) (EChain.self _) (DModel.green (clear 0)) z)).elim
    exact ⟨.gg_gg,twoFit (ys:=ys) (greenEdge (clear 0) (by omega))
      (greenEdge (clear 1) (by omega)) z⟩
  · exact ⟨.gg_g_g,triple sz clear cost⟩
  exact ⟨.gggg,wide clear high z⟩

private theorem side (sz : (unary B w).nodes.length = 4)
    (blue : Has X) (clean : Clean X) (clear : ∀ i, ¬ Has (ys i))
    (cost : (frame (unary B w) (arms X ys)).nodes.length = 9)
    (ban : Ban (unary B w) (frame (unary B w) (arms X ys)))
    (no : ¬ Enters (EightCover.shape (unary B w) .bgg) (frame (unary B w) (arms X ys))) :
    ∃ u, Enters (shape (unary B w) u) (frame (unary B w) (arms X ys)) := by
  have h := NineTime.few blue clear no
  have cases : n=0 ∨ n=1 := by omega
  rcases cases with rfl|rfl
  · exact (ban.single clean (sole sz cost)
      (EightChain.oneEnter 0 (EChain.self _))).elim
  have sum := pairMass sz cost
  change X.nodes.length + (ys 0).nodes.length = 4 at sum
  have x := pos X
  have y := pos (ys 0)
  by_cases a : X.nodes.length = 3
  · exact (ban.double clean a (twoFit (ys:=arms X ys)
      (EChain.self X) (DModel.green (clear 0)) _)).elim
  by_cases b : X.nodes.length = 1
  · rcases greenThree (clear 0) (by omega) with chain|fork
    · exact ⟨.b_chain,twoFit (ys:=arms X ys) blue chain _⟩
    exact ⟨.b_fork,twoFit (ys:=arms X ys) blue fork _⟩
  have gg := greenEdge (clear 0) (by omega)
  rcases blueEdge blue clean (by omega) with bg|gb
  · exact ⟨.bg_gg,twoFit (ys:=arms X ys) bg gg _⟩
  exact ⟨.gb_gg,twoFit (ys:=arms X ys) gb gg _⟩

private theorem marked (sz : (unary B w).nodes.length = 4) (u : Shift.Mark)
    (cost : (Shift.shape w false u).nodes.length = 9)
    (ban : Ban (unary B w) (Shift.shape w false u))
    (no : ¬ Enters (EightCover.shape (unary B w) .bgg) (Shift.shape w false u)) :
    ∃ v, Enters (shape (unary B w) v) (Shift.shape w false u) := by
  cases u with
  | root => rw [Shift.shape,sz] at cost; contradiction
  | plain xs clear => exact plain sz clear cost ban
  | side xs clear X blue clean => exact side sz blue clean clear cost ban no
  | twin xs clear =>
    exact ⟨.twin,EightChain.oneEnter (xs:=arms (unary B w) xs) 0 (EChain.self _)⟩

theorem cover {p Y T : Small.Bi} {w : Bi}
    (r : Shift.Order p Y w) (ok : Eight.permit hit p Y w .bgg T)
    (has : E (real (unary B w)) T) (len : T.n = 9)
    (one : ∀ {X : Bi}, Clean X → X.nodes.length = 4 → ¬ E T (real (T5.pair (unary B w) X)))
    (two : ∀ {X : Bi}, Clean X → X.nodes.length = 3 → ¬ E T (real (EightFour.two (unary B w) X))) :
    ∃ u : Candidate, E T (real (shape (unary B w) u)) ∧ E (real (shape (unary B w) u)) T := by
  obtain ⟨f,g⟩ := DModel.original ok.1.1.1.1.1
  rcases ShiftClass.classify r ok.1 with low|⟨u,l,k⟩
  · exact (low.2 ((NativeBranches.exact ..).mpr (ProfileTrees.law.trans has f))).elim
  have toT := ProfileTrees.law.trans ((NativeBranches.exact ..).mp l) g
  have fromT := ProfileTrees.law.trans f ((NativeBranches.exact ..).mp k)
  have eq : (Shift.shape w false u).nodes.length = 9 :=
    (Nat.le_antisymm (ProfileTrees.mono toT) (ProfileTrees.mono fromT)).trans len
  have reverse {A : Bi} (cost : A.nodes.length = 9)
      (e : Enters A (Shift.shape w false u)) : E T (real A) :=
    DUnique.reverse (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) toT)
      (cost.trans len.symm)
  have ban : Ban (unary B w) (Shift.shape w false u) := by
    constructor
    · intro X clean sz cmp
      exact one clean sz (reverse (by rw [T5Wide.pairSize r.payload.size,sz]) cmp)
    intro X clean sz cmp
    exact two clean sz (reverse (by rw [EightFour.twoSize r.payload.size,sz]) cmp)
  obtain ⟨v,e⟩ := marked r.payload.size u eq ban
    (fun sub => ok.2 (ProfileTrees.law.trans ((NativeBranches.exact ..).mp sub) toT))
  exact ⟨v,reverse (size r.payload.size v) e,
    ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) toT⟩

#print axioms cover
end TreeThree.NineCover
