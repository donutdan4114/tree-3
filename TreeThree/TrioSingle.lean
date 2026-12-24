import TreeThree.TrioShape
import TreeThree.TrioPatch

/-! After the first move with two singleton sides, none of the remaining
arms can contain its variable arm X. Store each subsequent triple below
one root with X as a fourth child. The two unary steps above X in every
padding move keep that move out of all stored triples. -/
namespace TreeThree.Trio
open TreeResearch NativeBranches FundingShapes EJ
open T5 (frame high)
open MixedOrder (Fits frameEnter)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total highGreen highSize)
open Shift (Payload)
open Small (E)

variable {w X : Bi} {T : Small.Bi} {a : Fin 3 → Bi} {j : Nat} {xs : List Small.Bi}

theorem lastFits (p : Plain a) {i : Fin 3} (e : Enters X (a i)) :
    Fits (last X) a := by
  let f := Equiv.swap (2 : Fin 3) i
  refine ⟨f,f.injective,?_⟩
  intro z
  rcases (by decide : ∀ z : Fin 3, z=0 ∨ z=1 ∨ z=2) z with rfl|rfl|rfl
  · exact DModel.green (p _)
  · exact DModel.green (p _)
  rw [show f 2 = i from Equiv.swap_apply_left _ _]
  exact e

theorem replaySingleAll (s : Payload w) (big : 25 ≤ j) (g : Single w T)
    (ok : TreeLegal j (T::xs)) (all : ∀ U ∈ xs, Triple w U) : Replace j (Single w) xs := by
  obtain ⟨X,c,h⟩ := g
  have fit : 7 + X.nodes.length ≤ j := by
    rw [←lastSize s,h.size]
    exact ok.1
  let S := { a : Fin 3 → Bi // Plain a ∧ ∀ i, ¬Enters X (a i) }
  let old (u : S) := root w u.val
  let out (u : S) := root w (last (frame X u.val))
  let pad (k : Nat) := root w (last (stem C k (high X)))
  have pure (u : S) : ¬Has (frame X u.val) := Eleven.Pack.noBlue c u.property.1
  refine patch (k:=9+X.nodes.length) s big old out pad ?_ ?_ ?_ (by omega) ?_
    (fun u => singleReal w (pure u)) (fun k => singleReal w (stems (highGreen c) k).1)
    ok.2.2 ?_
  · intro u
    unfold out old
    rw [lastSize s,rootSize s,Eleven.Pack.frameSize]
    simp only [show List.finRange 3 = [0,1,2] by decide,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,total]
    omega
  · intro u v e
    have cmp := (singleOrder (X:=frame X u.val) s (pure v)).mp ((NativeBranches.exact ..).mp e)
    exact frameEnter (Eleven.Pack.frameOrder v.property.2 cmp) _
  · intro k
    unfold pad
    rw [lastSize s,(stems (highGreen c) k).2.2,highSize]
    omega
  · intro k u e
    have cmp := (singleOrder (X:=stem C k (high X)) s (pure u)).mp e
    exact noPack u.property.2 (into (stems (highGreen c) k).2.1 cmp)
  intro U m
  obtain ⟨a,p,eq⟩ := all U m
  refine ⟨⟨a,p,?_⟩,eq⟩
  intro i e
  exact ok.2.1 U m (ProfileTrees.law.trans h.2 (ProfileTrees.law.trans
    ((NativeBranches.exact ..).mp (frameEnter (lastFits p e) _)) eq.1))

theorem replaySingle (s : Payload w) (big : 25 ≤ j) (g : Single w T)
    (ok : TreeLegal j (T::xs)) (all : ∀ U ∈ xs, Pair w U) : Replace j (Single w) xs := by
  rw [←pairIff s] at all
  exact replaySingleAll s big g ok (fun U m => (all U m).1)

#print axioms replaySingleAll
#print axioms replaySingle
end TreeThree.Trio
