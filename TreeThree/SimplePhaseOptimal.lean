import TreeThree.SimplePhase

/-! Any optimal simple phase ends with the same two shapes in order.
The preceding pairs carry an optimal open game on their sides. -/
namespace TreeThree.SimplePhase
open TreeResearch NativeBranches FundingShapes EJ
open GlobalExchange (peakSpec)
open T5 (pair)
open T5Wide (Open wrap)
open MarkedNext (Simple SameTree simpleCases)
variable {p Y : Small.Bi} {w : Bi} {t : Nat} {xs : List Small.Bi}

def Link (w : Bi) (T U : Small.Bi) :=
  ∃ A, U = real A ∧ SameTree (pair (unary B w) A) T

def History (w : Bi) (xs ys : List Small.Bi) :=
  ∃ pre S Z, xs = pre ++ [S,Z] ∧
    SameTree (unary C (unary B w)) S ∧ SameTree (unary B w) Z ∧
    List.Forall₂ (Link w) pre ys

theorem extract (r : Shift.Order p Y w) (ok : TreeLegal (t+5) xs)
    (all : ∀ T∈xs, Simple p Y w T) :
    ∃ ys, TreeLegal t ys ∧ (∀ U∈ys, Open U) ∧ xs.length ≤ ys.length+2 ∧
      (∀ U∈ys, ∃ T∈xs, ∃ A, U = real A ∧ SameTree (pair (unary B w) A) T) ∧
      (xs.length = ys.length+2 → History w xs ys) := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,by simp⟩
  | cons T xs ih =>
    have tail (U) (m : U∈xs) := all U (.tail _ m)
    rcases simpleCases r (all T (.head _)) with eq|eq|⟨A,c,eq⟩
    · have empty := rootLast r eq ok tail
      exact ⟨[],trivial,by simp [empty]⟩
    · rcases singleLast r eq ok tail with rfl|⟨Z,rfl,hz⟩
      · exact ⟨[],trivial,by simp⟩
      exact ⟨[],trivial,by simp,by simp,by simp,fun _ => ⟨[],T,Z,rfl,eq,hz,.nil⟩⟩
    obtain ⟨ys,leg,good,len,each,endgame⟩ := ih ok.2.2 tail
    refine ⟨real A::ys,⟨?_,?_,leg⟩,List.forall_mem_cons.mpr ⟨admit c,good⟩,?_,?_,?_⟩
    · have fit := ok.1
      rw [←eq.size,T5Wide.pairSize r.payload.size] at fit
      change A.nodes.length ≤ t
      omega
    · intro U m e
      obtain ⟨V,k,D,rfl,sub⟩ := each U m
      have cmp := (NativeBranches.exact ..).mp
        (EightFour.pairMono (unary B w) ((NativeBranches.exact ..).mpr e))
      exact ok.2.1 _ k (ProfileTrees.law.trans eq.2 (ProfileTrees.law.trans cmp sub.1))
    · rw [List.length_cons,List.length_cons]
      omega
    · intro U m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨T,.head _,A,rfl,eq⟩
      obtain ⟨V,k,D,e,g⟩ := each _ m
      exact ⟨V,.tail _ k,D,e,g⟩
    intro n
    rw [List.length_cons,List.length_cons] at n
    obtain ⟨pre,S,Z,k,s,z,pairs⟩ := endgame (by omega)
    exact ⟨T::pre,S,Z,by simp only [k,List.cons_append],s,z,.cons ⟨A,rfl,eq⟩ pairs⟩

theorem optimal (r : Shift.Order p Y w) (best : Phase.Best (t+5) (Simple p Y w) xs) :
    ∃ ys, Phase.Best t Open ys ∧ History w xs ys := by
  obtain ⟨ys,leg,good,len,_,last⟩ := extract r best.1 best.2.1
  have hi := (peakSpec t Open).2 ys leg good
  have k := best.2.2.trans (exactAll r t)
  exact ⟨ys,⟨leg,good,by omega⟩,last (by omega)⟩

theorem realize (r : Shift.Order p Y w) (best : Phase.Best t Open xs) :
    Phase.Best (t+5) (Simple p Y w) (xs.map (wrap (unary B w)) ++ ending w) := by
  obtain ⟨leg,good⟩ := pack r best.1 best.2.1
  refine ⟨leg,good,?_⟩
  rw [List.length_append,List.length_map,best.2.2,exactAll r]
  rfl

#print axioms optimal
#print axioms realize
end TreeThree.SimplePhase
