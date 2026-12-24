import TreeThree.TenthWarm

/-! A first triple with two leaves would ban its remaining arm
individually from every later forest. Use that arm as a marker to
store the whole forest in a single position of a triple. -/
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


def one (A : Bi) (m : Nat) := arms A (gs m)

theorem oneClear (a : ¬ Has A) (m : Nat) (i) : ¬Has (one A m i) := by
  cases i using Fin.cases with
  | zero => exact a
  | succ => exact Eight.green

theorem oneSize (s : Payload w) (A : Bi) (m : Nat) :
    (tree w (one A m)).nodes.length = 5 + (A.nodes.length + m) := by
  rw [tree,T5.frameSize s.size]
  simp only [List.finRange,List.map_ofFn]
  simp only [one,List.ofFn_succ,Function.comp_def,T5.main,T5.slot,List.sum_cons]
  simp [gs,show (leaf C).nodes.length=1 from rfl]

theorem place (clear : ∀ i, ¬Has (xs i)) (big : m+1 ≤ n)
    (j : Fin n) (a : Enters A (xs j)) : Fits (one A m) xs := by
  let i := Fin.castLE big 0
  let f := Equiv.swap i j ∘ Fin.castLE big
  refine ⟨f,(Equiv.swap i j).injective.comp (fun {_ _} h =>
    Fin.ext (congrArg (Fin.val (n:=n)) h)),?_⟩
  intro u
  cases u using Fin.cases with
  | zero =>
    have h : f 0 = j := Equiv.swap_apply_left i j
    rw [h]
    exact a
  | succ u => exact DModel.green (clear _)

private structure Tall (A : Bi) extends Forest where
  miss : ∀ i, ¬Enters A (xs i)

private def Tall.out (f : Tall A) := one (frame A f.xs) 2

private theorem packClear (a : ¬Has A) (f : Tall A) : ¬ Has (frame A f.xs) := by
  intro h
  obtain ⟨i,b⟩ := hasNode.mp h
  cases i using Fin.cases with
  | zero => exact a b
  | succ i => exact f.clear i b

private theorem packPrice (s : Payload w) (size : A.nodes.length ≤ 6) (f : Tall A) :
    (tree w f.out).nodes.length ≤ (f.old w).nodes.length + 9 := by
  rw [Tall.out,oneSize s,Forest.old,tree,T5.frameSize s.size,frame,GoucherSize.sizeGraft]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,T5.main,T5.slot,Function.comp_def,List.sum_cons]
  omega

private theorem packOrder (w : Bi) (f g : Tall A) (h : Fits f.out g.out) :
    Enters (f.old w) (g.old w) := by
  obtain ⟨u,_,sub⟩ := h
  have e : Enters (frame A f.xs) (frame A g.xs) := by
    have e := sub 0
    cases eq : u 0 using Fin.cases with
    | zero => rw [eq] at e; exact e
    | succ i =>
      rw [eq] at e
      have le : (frame A f.xs).nodes.length ≤ 1 := EChain.mono e
      have up := EChain.mono (MixedOrder.main (z:=A) f.xs)
      have lt : A.nodes.length < (frame A f.xs).nodes.length := by
        by_contra! bad
        exact Twin.larger A f.xs (SevenArms.rev (MixedOrder.main _) (by omega))
      have := NineCover.pos A
      omega
  rcases (constructorLaw ..).mp e with ⟨_,v,inj,cmp⟩|⟨i,d⟩
  · exact frameEnter (MixedOrder.cancel (z:=A) ⟨v,fun {_ _} => inj _ _,cmp⟩) _
  cases i using Fin.cases with
  | zero => exact (Twin.larger _ _ d).elim
  | succ j => exact (g.miss j (into (MixedOrder.main _) d)).elim

theorem noTall (r : Shift.Order p Y w) (opt : Best 10 (Wide p Y w) (T::rest))
    (a : ¬Has A) (size : A.nodes.length ≤ 6)
    (sub : E T (real (tree w (one A 2)))) : False := by
  apply denyTriple r opt (fun f : Tall A => f.old w) Tall.out
    (packPrice r.payload size) (packOrder w) (fun f => oneClear (packClear a f) 2)
  intro U m
  obtain ⟨f,eq⟩ := getForest r (opt.2.1 U (.tail _ m))
  have miss (i) : ¬ Enters A (f.xs i) := by
    intro e
    have h := frameEnter (place f.clear f.big i e) (unary B w)
    exact opt.1.2.1 U m (ProfileTrees.law.trans sub
      (ProfileTrees.law.trans ((NativeBranches.exact ..).mp h) eq.1))
  exact ⟨⟨f,miss⟩,eq⟩

#print axioms noTall
end TreeThree.Tenth
