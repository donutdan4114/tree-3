import TreeThree.MarkedNextWide
import TreeThree.NineCoverStats

/-! A short replay lemma for the tenth turn. Each piece can have
more than one admissible representation. -/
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

private theorem rerun {S : Type} (_s : Shift.Payload w) (old out : S → Bi)
    (price : ∀ i, (out i).nodes.length ≤ (old i).nodes.length + k)
    (reflect : ∀ i j, Enters (out i) (out j) → Enters (old i) (old j))
    (ok : TreeLegal t rest) (all : ∀ U ∈ rest, ∃ i, SameTree (old i) U) :
    ∃ after, TreeLegal (t+k) after ∧ after.length = rest.length ∧
      ∀ R ∈ after, ∃ i Z, R = real (out i) ∧ Z ∈ rest ∧ SameTree (old i) Z := by
  induction rest generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T rest ih =>
    obtain ⟨i,e⟩ := all T (.head _)
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    rw [show t+1+k = t+k+1
      by omega] at leg
    refine ⟨real (out i)::ys,⟨?_,?_,leg⟩,by simp [len],?_⟩
    · exact (price i).trans
        (Nat.add_le_add_right ((ProfileTrees.mono e.1).trans ok.1) _)
    · intro U m cmp
      obtain ⟨j,Z,rfl,mem,f⟩ := each U m
      have sub := reflect i j ((NativeBranches.exact ..).mpr cmp)
      exact ok.2.1 Z mem (ProfileTrees.law.trans e.2
        (ProfileTrees.law.trans ((NativeBranches.exact ..).mp sub) f.1))
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨i,T,rfl,.head _,e⟩
    obtain ⟨j,Z,u,mem,f⟩ := each U m
    exact ⟨j,Z,u,.tail _ mem,f⟩


theorem run {S : Type} (s : Shift.Payload w) (old out : S → Bi)
    (price : ∀ i, (out i).nodes.length ≤ (old i).nodes.length + k)
    (reflect : ∀ i j, Enters (out i) (out j) → Enters (old i) (old j))
    (ok : TreeLegal t rest) (all : ∀ U ∈ rest, ∃ i, SameTree (old i) U) :
    ∃ after, TreeLegal (t+k) after ∧ after.length = rest.length ∧
      ∀ R ∈ after, ∃ i, R = real (out i) := by
  obtain ⟨ys,leg,len,each⟩ := rerun s old out price reflect ok all
  refine ⟨ys,leg,len,?_⟩
  intro R m
  obtain ⟨i,_,eq,_⟩ := each R m
  exact ⟨i,eq⟩

#print axioms run
end TreeThree.Tenth
