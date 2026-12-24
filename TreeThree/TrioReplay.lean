import TreeThree.TrioPatch
import TreeThree.TrioChoice
import TreeThree.TrioShape

/-! The price of a replay never exceeds the first singleton turn
less one. Padding with two copies of the smaller marker is affordable. -/
namespace TreeThree.Trio
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open T5 (frame arms high)
open EightCover (two)
open MixedOrder (Fits frameEnter frameMatch)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total matchRoot upGreen highGreen highSize)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open Phase (Best)

variable {w A D X Y Z : Bi} {T U V : Small.Bi} {a b : Fin 3 → Bi}
  {t k j n : Nat} {xs : List Small.Bi}

theorem Row.price (s : Payload w) (fit : 6 + A.nodes.length + D.nodes.length ≤ j)
    (x : Row A D) : (root w x.out).nodes.length ≤ (root w x.old).nodes.length+(j-1) := by
  have := NineCover.pos D
  cases x <;>
    simp only [out,old,lowSize s,highSize,rsize,Eleven.Pack.frameSize,rootSize s,total,
      show List.finRange 2 = [0,1] by decide, show List.finRange 3 = [0,1,2] by decide,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;>
    try omega
  rename_i X v _ _ _ _ _ _
  change _ ≤ 5 + (X.nodes.length + (v 0).nodes.length + (v 1).nodes.length) + (j-1)
  omega

def front (A : Bi) (k : Nat) := low (stem C k (raise3 A)) (raise3 A)

theorem frontSize (s : Payload w) (c : ¬Has A) (k : Nat) :
    (root w (front A k)).nodes.length = 12 + 2*A.nodes.length + k := by
  rw [front,lowSize s,(stems (rc c) k).2.2,rsize]; omega

theorem frontMiss (c : ¬Has A) (i) (x : Row A D) : ¬Fits (front A i) x.out := by
  have large := (stems (rc c) i).2.1
  have h : Enters (high A) (raise3 A) := SevenArms.up _
  intro hit
  have e : Fits (low (raise3 A) (raise3 A)) x.out := by
    obtain ⟨f,u,v⟩ := selfLow large (EChain.self (raise3 A))
    obtain ⟨g,a,b⟩ := hit
    exact ⟨g ∘ f,a.comp u,fun j => into (v j) (b (f j))⟩
  cases x with
  | left _ _ ma | both _ _ _ _ _ _ ma =>
    rcases splitLow e with ⟨_,k⟩|⟨k,_⟩ <;> exact noPack ma (into h k)
  | right =>
    rcases splitLow e with ⟨k,_⟩|⟨_,k⟩ <;> exact noDown (EChain.self _) k

theorem Row.valid (w : Bi) (c : ¬Has A) (d : ¬Has D) (x : Row A D) :
    Pair w (real (root w x.out)) := by
  cases x with
  | left u p => exact pairReal w (highGreen d) (Eleven.Pack.noBlue c p)
  | right u p => exact pairReal w (highGreen c) (Eleven.Pack.noBlue d p)
  | both X v h p => exact pairReal w (rc h) (Eleven.Pack.noBlue c p)

theorem replayPair (s : Payload w) (big : 25 ≤ j) (g : Pair w T)
    (ok : TreeLegal j (T::xs)) (all : ∀ U ∈ xs, Triple w U) : Replace j (Pair w) xs := by
  obtain ⟨A,D,c,d,le,eq⟩ := g
  have fit := eq.size.le.trans ok.1
  rw [lowSize s] at fit
  refine patch s big (fun x : Row A D => root w x.old) (fun x => root w x.out)
    (fun i => root w (front A i)) (Row.price s fit) ?_ (frontSize s c) (by omega) ?_
    (Row.valid w c d) (fun i => pairReal w (stems (rc c) i).1 (rc c)) ok.2.2 ?_
  · intro x y e
    have cmp := matchRoot s (y.plain c d) ((NativeBranches.exact ..).mp e)
    exact frameEnter (Row.reflect le cmp) _
  · intro i x e
    exact frontMiss c i x (matchRoot s (x.plain c d) e)
  intro U m
  exact chooseRow (all U m) (fun e => ok.2.1 U m (ProfileTrees.law.trans eq.2 e))

#print axioms Row.price
#print axioms frontMiss
#print axioms replayPair

end TreeThree.Trio
