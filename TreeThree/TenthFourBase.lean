import TreeThree.TenthReplay
import TreeThree.NineQuadOrder
import TreeThree.NineTripleOrder

/-! Once an edge and three leaf sides have been played, a later frame
with at least four sides has only leaves. Encode that width as a path.
The remaining triples use the order-reflecting two-vertex padding. -/
namespace TreeThree.Tenth.Four
open TreeResearch NativeBranches FundingShapes EJ
open Small (E)
open Shift (Payload)
open T5 (arms frame forkTop)
open DPrelude (green)
open Greens (gs)
open MixedOrder (Fits frameEnter frameMatch)
open NineQuad (triple tripleOrder tripleClear tripleSize quad)
open MarkedNext (SameTree Wide wideValid wideCases)

variable {p Y T : Small.Bi} {w U : Bi} {n k : Nat} {xs : Fin n → Bi}

def sides (k : Nat) := arms (green k) (gs 3)

def target (w : Bi) := frame (unary B w) (sides 1)

inductive Item where
  | leaves (n : Nat) (big : 4 ≤ n)
  | three (xs : Fin 3 → Bi) (c : ∀ i, ¬ Has (xs i))

def old (w : Bi) : Item → Bi
  | .leaves n _ => frame (unary B w) (gs n)
  | .three xs _ => frame (unary B w) xs

noncomputable def out (w : Bi) : Item → Bi
  | .leaves n _ => frame (unary B w) (sides (n-4))
  | .three xs _ => frame (unary B w) (triple xs)

theorem clear (k : Nat) (i) : ¬Has (sides k i) := by
  cases i using Fin.cases with
  | zero => exact EChain.blue_not_stem _ k
  | succ => exact Eight.green

theorem asQuad (k : Nat) : ∃ n, ∃ xs : Fin n → Bi,
    (∀ i, ¬ Has (xs i)) ∧ sides k = quad xs := by
  cases k with
  | zero => exact ⟨0,fun _ => leaf C,fun _ => Eight.green,rfl⟩
  | succ k => exact ⟨1,fun _ => green k,fun _ => EChain.blue_not_stem _ k,rfl⟩

theorem fit (big : 4 ≤ n) (c : ∀ i, ¬ Has (xs i)) (a : Fin n)
    (sz : 2 ≤ (xs a).nodes.length) : Fits (sides 1) xs := by
  let f : Fin 4 → Fin n := Fin.castLE big
  have inj : Function.Injective f := fun _ _ e => Fin.ext (congrArg (Fin.val (n:=n)) e)
  let g := Equiv.swap (f 0) a
  refine ⟨g ∘ f,g.injective.comp inj,?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Function.comp_apply,g,Equiv.swap_apply_left]
    exact NineCover.greenEdge (c a) sz
  | succ => exact DModel.green (c _)

theorem classify (r : Shift.Order p Y w) (h : Wide p Y w T)
    (avoid : ¬ E (real (target w)) T) : ∃ i, SameTree (old w i) T := by
  obtain ⟨n,us,c,le,eq⟩ := wideCases r h
  rcases Nat.eq_or_lt_of_le le with rfl|big
  · exact ⟨.three us c,eq⟩
  have one (i) : (us i).nodes.length = 1 := by
    have := NineCover.pos (us i)
    by_contra ne
    exact avoid (ProfileTrees.law.trans ((NativeBranches.exact ..).mp
      (frameEnter (fit big c i (by omega)) _)) eq.1)
  have sub : E (real (frame (unary B w) (gs n))) (real (frame (unary B w) us)) :=
    (NativeBranches.exact ..).mp (frameEnter ⟨id,Function.injective_id,
      fun i => DModel.green (c i)⟩ _)
  have same : (frame (unary B w) (gs n)).nodes.length = (frame (unary B w) us).nodes.length := by
    rw [NineTriple.leafSize r.payload,T5.frameSize r.payload.size]
    simp [one,List.map_const']
  exact ⟨.leaves n big,ProfileTrees.law.trans sub eq.1,
    ProfileTrees.law.trans eq.2 (DUnique.reverse sub same)⟩

theorem dim (s : Payload w) (k : Nat) :
    (frame (unary B w) (sides k)).nodes.length = 9+k := by
  rw [T5.frameSize s.size]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil,Function.comp_apply,
    Nat.add_zero]
  change 5 + ((green k).nodes.length + (1+(1+1))) = _
  rw [green,EChain.stemSize]
  omega

theorem paid (s : Payload w) (i : Item) :
    (out w i).nodes.length ≤ (old w i).nodes.length + 2 := by
  cases i with
  | leaves n big =>
    rw [out,old,dim s,NineTriple.leafSize s]; omega
  | three xs c =>
    rw [out,old,T5.frameSize s.size,T5.frameSize s.size]
    have := tripleSize c
    omega

theorem valid (r : Shift.Order p Y w) (i : Item) : Wide p Y w (real (out w i)) := by
  cases i with
  | leaves n => exact wideValid r (clear _) (by decide)
  | three xs c => exact wideValid r (tripleClear c) (by decide)

theorem reflect (s : Payload w) (i j : Item) (e : Enters (out w i) (out w j)) :
    Enters (old w i) (old w j) := by
  cases i with
  | leaves n big =>
    cases j with
    | leaves m large =>
      have h := EChain.mono e
      rw [out,out,dim s,dim s] at h
      have le : n ≤ m := by omega
      exact frameEnter (xs:=gs n) (ys:=gs m) ⟨Fin.castLE le,fun _ _ eq => Fin.ext (congrArg (Fin.val (n:=m)) eq),
        fun _ => EChain.self _⟩ _
    | three ys c =>
      have : 4 ≤ 3 := (frameMatch s.size (EightGreen.noTag (tripleClear c)) e).le
      contradiction
  | three xs c =>
    cases j with
    | leaves m large =>
      have h := frameMatch s.size (EightGreen.noTag (clear (m-4))) e
      obtain ⟨k,us,d,eq⟩ := asQuad (m-4)
      rw [eq] at h
      exact (NineQuad.noLong c h).elim
    | three ys d =>
      exact frameEnter (tripleOrder c d (frameMatch s.size
        (EightGreen.noTag (tripleClear d)) e)) _

#print axioms classify
#print axioms reflect
end TreeThree.Tenth.Four
