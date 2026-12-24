import TreeThree.TenthTall
import TreeThree.NineTriplePrefix

/-! If the first forest contains two edges, each later forest has
at most one nonleaf side. Store that side in a fork and record the
number of remaining leaves by a path. -/
namespace TreeThree.Tenth
open TreeResearch NativeBranches FundingShapes EJ
open Small (E)
open Shift (Payload)
open T5 (arms frame)
open MixedOrder (Fits frameEnter frameMatch)
open MarkedNext (Wide SameTree)
open DPrelude (green)
open Greens (gs)
open Phase (Best)

variable {p Y T U : Small.Bi} {w z X A D V : Bi} {t k n m : Nat}
  {xs : Fin n → Bi} {ys : Fin m → Bi} {rest : List Small.Bi}

open NineTriple (doubles)

theorem placeTwo (clear : ∀ i, ¬Has (xs i)) (big : 3 ≤ n)
    {i j : Fin n} (ne : i ≠ j) (a : 2 ≤ (xs i).nodes.length) (b : 2 ≤ (xs j).nodes.length) :
    Fits doubles xs := by
  let s := Equiv.swap (Fin.castLE big 0) i
  let g := s ∘ Fin.castLE big
  have zero : g 0 = i := Equiv.swap_apply_left _ _
  have inj : Function.Injective g :=
    s.injective.comp (fun {_ _} h => Fin.ext (congrArg (Fin.val (n:=n)) h))
  let f := Equiv.swap (g 1) j ∘ g
  have first : f 0 = i := by
    change Equiv.swap (g 1) j (g 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => absurd (inj h) (by decide))
      (by rwa [zero]),zero]
  have next : f 1 = j := Equiv.swap_apply_left _ _
  refine ⟨f,(Equiv.swap _ _).injective.comp inj,?_⟩
  intro u
  rcases (by decide : ∀ u : Fin 3, u=0 ∨ u=1 ∨ u=2) u with rfl|rfl|rfl
  · rw [first]
    exact NineCover.greenEdge (clear _) a
  · rw [next]
    exact NineCover.greenEdge (clear _) b
  exact DModel.green (clear _)

namespace Edge

structure Alone where
  X : Bi
  clear : ¬ Has X
  n : Nat

def Alone.old (w : Bi) (i : Alone) := tree w (one i.X i.n)
def bud (X : Bi) := T5.pair X (leaf C)
def Alone.out (i : Alone) := arms (leaf C) (EightCover.two (bud i.X) (green i.n))

theorem classify (clear : ∀ i, ¬Has (xs i)) (big : 3 ≤ n)
    (miss : ¬ Fits doubles xs) (w : Bi) :
    ∃ i : Alone, Enters (i.old w) (tree w xs) ∧ Enters (tree w xs) (i.old w) := by
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨i,h⟩ : ∃ i : Fin (n+1), ∀ j, j ≠ i → (xs j).nodes.length = 1 := by
      by_cases existsLarge : ∃ i, 2 ≤ (xs i).nodes.length
      · obtain ⟨i,a⟩ := existsLarge
        refine ⟨i,?_⟩
        intro j ne
        have pos := NineCover.pos (xs j)
        by_contra bad
        exact miss (placeTwo clear big (Ne.symm ne) a (by omega))
      refine ⟨0,?_⟩
      intro j _
      have pos := NineCover.pos (xs j)
      have le : ¬ 2 ≤ (xs j).nodes.length := fun h => existsLarge ⟨j,h⟩
      omega
    refine ⟨⟨xs i,clear i,n⟩,frameEnter (place clear le_rfl i (EChain.self _)) _,?_⟩
    apply frameEnter
    let f := Equiv.swap i 0
    refine ⟨f,f.injective,?_⟩
    intro j
    have zero : f i = 0 := Equiv.swap_apply_left i 0
    by_cases eq : j = i
    · rw [eq,zero]
      exact EChain.self _
    have e : Enters (xs j) (leaf C) := SevenArms.rev (DModel.green (clear _)) (h j eq).symm
    cases u : f j using Fin.cases with
    | zero => exact (eq (f.injective (u.trans zero.symm))).elim
    | succ => exact e

theorem pureBud (a : ¬Has X) : ¬Has (bud X) := by
  intro h
  obtain ⟨i,b⟩ := hasNode.mp h
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact a b
  exact Eight.green b

theorem clear (i : Alone) (j) : ¬Has (i.out j) := by
  rcases (by decide : ∀ u : Fin 3, u=0 ∨ u=1 ∨ u=2) j with rfl|rfl|rfl
  · exact Eight.green
  · exact pureBud i.clear
  exact EChain.blue_not_stem _ _

theorem price (s : Payload w) (i : Alone) :
    (tree w i.out).nodes.length ≤ (i.old w).nodes.length + 9 := by
  rw [Alone.old,oneSize s,tree,T5.frameSize s.size]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil,Function.comp_apply,
    Nat.add_zero]
  change 5 + (1 + ((bud i.X).nodes.length + (green i.n).nodes.length)) ≤ _
  rw [bud,EightFour.pairSize,green,EChain.stemSize,show (leaf C).nodes.length=1 from rfl]
  omega

theorem budOrder (clear : ¬ Has D) (e : Enters (bud X) (bud D)) : Enters X D := by
  have bound (i) : Enters (one D 1 i) D := by
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact EChain.self _
    exact DModel.green clear
  rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨i,d⟩
  · exact into (sub 0) (bound _)
  exact into (MixedOrder.main _) (into d (bound _))

theorem reflect (w : Bi) (i j : Alone) (h : Fits i.out j.out) :
    Enters (i.old w) (j.old w) := by
  obtain ⟨f,inj,sub⟩ := MixedOrder.cancel (z:=leaf C) (xs:=EightCover.two (bud i.X) (green i.n))
    (ys:=EightCover.two (bud j.X) (green j.n)) h
  have first := sub 0
  have next := sub 1
  have x : Enters i.X j.X := by
    rcases EJPrelude.twoCases (f 0) with u|u <;> rw [u] at first
    · exact budOrder j.clear first
    exact (EJPrelude.noStem (by decide : 1 < 2) j.n first).elim
  have n : i.n ≤ j.n := by
    have eq : f 1 = 1 := by
      rcases EJPrelude.twoCases (f 0) with u|u
      · rcases EJPrelude.twoCases (f 1) with v|v
        · exact absurd (inj (u.trans v.symm)) (by decide)
        exact v
      rw [u] at first
      exact (EJPrelude.noStem (by decide : 1 < 2) j.n first).elim
    rw [eq] at next
    have le : (green i.n).nodes.length ≤ (green j.n).nodes.length := EChain.mono next
    rw [green,green,EChain.stemSize,EChain.stemSize] at le
    omega
  exact NineMix.blueEnter _ x (xs:=gs i.n) (ys:=gs j.n)
    ⟨Fin.castLE n,fun _ _ h => Fin.ext (congrArg (Fin.val (n:=j.n)) h),fun _ => EChain.self _⟩

end Edge

theorem noEdges (r : Shift.Order p Y w) (opt : Best 10 (Wide p Y w) (T::rest))
    (sub : E T (real (tree w doubles))) : False := by
  apply denyTriple r opt (Edge.Alone.old w) Edge.Alone.out
    (Edge.price r.payload) (Edge.reflect w) Edge.clear
  intro U m
  obtain ⟨n,us,c,big,eq⟩ := MarkedNext.wideCases r (opt.2.1 U (.tail _ m))
  have miss : ¬Fits doubles us := fun f => opt.1.2.1 _ m (ProfileTrees.law.trans sub
    (ProfileTrees.law.trans ((NativeBranches.exact ..).mp (frameEnter f _)) eq.1))
  obtain ⟨i,a,b⟩ := Edge.classify c big miss w
  exact ⟨i,ProfileTrees.law.trans ((NativeBranches.exact ..).mp a) eq.1,
    ProfileTrees.law.trans eq.2 ((NativeBranches.exact ..).mp b)⟩

#print axioms noEdges
end TreeThree.Tenth
