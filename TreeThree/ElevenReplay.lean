import TreeThree.ElevenReplayChoose

/-! A continuation of a first triple can be played entirely with
triples. This works for every later width, even without the bound
of four after the tenth turn. The extra charge is three copies of
the marker and five new green vertices. -/
namespace TreeThree.Eleven
open TreeResearch NativeBranches FundingShapes EJ
open Small (E)
open Shift (Payload)
open T5 (arms frame pair)
open MixedOrder (Fits frameEnter frameMatch main)
open MarkedNext (Wide SameTree)

variable {p Y T U : Small.Bi} {w M X A D V : Bi} {t n m : Nat}
  {us : Fin n → Bi} {vs : Fin m → Bi}


variable {xs : List Small.Bi}

theorem replayAt (r : Shift.Order p Y w) (ok : TreeLegal t (T::xs))
    (all : ∀ U ∈ xs, Wide p Y w U) (top : Triple w T) :
    ∃ ys, TreeLegal (t+1+(3*(T.n-4)+5)) ys ∧ ys.length = xs.length ∧
      ∀ U ∈ ys, Wide p Y w U ∧ Triple w U := by
  obtain ⟨hs,c,eq⟩ := top
  have a := Pack.markerClear c
  have rep : ∀ U ∈ xs, ∃ f : Pack.Row (Pack.marker hs), SameTree (f.old w) U := by
    intro U m
    exact Pack.choose r (all U m) (fun e => ok.2.1 U m (ProfileTrees.law.trans eq.2 e))
  obtain ⟨ys,leg,len,each⟩ := Tenth.run r.payload (Pack.Row.old w) (Pack.Row.out w)
    (fun f => (Pack.Row.size r.payload f).le) (Pack.Row.reflect r.payload a) ok.2.2 rep
  have size := (Pack.markerSize r.payload hs).trans eq.size
  rw [show T.n-4 = (Pack.marker hs).nodes.length by omega]
  refine ⟨ys,leg,len,?_⟩
  intro U m
  obtain ⟨f,rfl⟩ := each U m
  have green := Pack.Row.green a f
  have self := (NativeBranches.exact ..).mp (EChain.self (f.out w))
  exact ⟨MarkedNext.wideValid r green (by decide),f.side,green,self,self⟩

theorem replaySmall (r : Shift.Order p Y w) (ok : TreeLegal t (T::xs))
    (all : ∀ U ∈ xs, Wide p Y w U) (top : Triple w T) :
    ∃ ys, TreeLegal (4*t-6) ys ∧ ys.length = xs.length ∧
      ∀ U ∈ ys, Wide p Y w U ∧ Triple w U := by
  obtain ⟨ys,leg,len,each⟩ := replayAt r ok all top
  obtain ⟨hs,_,eq⟩ := top
  have size := (Pack.markerSize r.payload hs).trans eq.size
  have cap : T.n ≤ t := ok.1
  exact ⟨ys,relax leg (by omega),len,each⟩

theorem replay (r : Shift.Order p Y w) (ok : TreeLegal t (T::xs))
    (all : ∀ U ∈ xs, Wide p Y w U) (top : Triple w T) :
    ∃ ys, TreeLegal (5*t+20) ys ∧ ys.length = xs.length ∧
      ∀ U ∈ ys, Wide p Y w U ∧ Triple w U := by
  obtain ⟨ys,leg,len,each⟩ := replaySmall r ok all top
  exact ⟨ys,relax leg (by omega),len,each⟩

#print axioms replayAt
#print axioms replaySmall
#print axioms replay
end TreeThree.Eleven
