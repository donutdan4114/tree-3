import TreeThree.TwinCodeOrder
import TreeThree.TwinRows

/-! At the first tree P without z, every later side misses P.
This is the invariant needed to replay all remaining moves. -/
namespace TreeThree.Twin
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open Small (E hit)
open Shift (Clean Payload)
open DModel (raw view)
open T5 (arms frame)
open TwinRows (Inside lowValid)
open NineQuad (Remain)

variable {p Y T U : Small.Bi} {w P : Bi} {xs : List Small.Bi} {t : Nat}

theorem lowClean (r : Shift.Order p Y w) (h : Remain p Y w .twin T) (lo : Inside w T) :
    Clean (raw (view T)) := by
  rcases ShiftClass.classify r h.1.1 with ⟨c,_⟩|⟨u,f,_⟩
  · exact c
  have e : Enters (unary B w) (Shift.shape w false u) := by
    cases u with
    | root => exact EChain.self _
    | plain | side | twin => exact MixedOrder.main _
  exact (lo (ProfileTrees.law.trans ((NativeBranches.exact ..).mp (into e f))
    (DModel.original h.1.1.1.1.1.1).2)).elim

theorem classify (r : Shift.Order p Y w) (h : Remain p Y w .twin T)
    (no : ¬ E (real P) T) : ∃ i : Form w P, Same i.old (raw (view T)) := by
  have ok := h.1.1.1.1.1.1
  have miss : ¬ Enters P (raw (view T)) := fun e =>
    no (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) (DModel.original ok).2)
  by_cases lo : Inside w T
  · exact ⟨.low _ (DModel.mark ok) (lowClean r h lo) miss,EChain.self _,EChain.self _⟩
  have pack {n : Nat} {us : Fin n → Bi} (c : ∀ i, Clean (us i))
      (e : Same (frame (unary B w) us) (raw (view T))) :
      ∃ i : Form w P, Same i.old (raw (view T)) := by
    refine ⟨.frame us c ?_,e⟩
    intro j d
    exact miss (into d (into (rootChild (a:=arms (unary B w) us) j.succ) e.1))
  obtain ⟨i,e⟩ := TwinRows.classify r ⟨h,lo⟩
  cases i with
  | root => exact ⟨.root,e⟩
  | plain us k => exact pack (us:=us) (fun j => Eight.Multi.greenClean (k j)) e
  | side us k le X _ c =>
    apply pack (us:=arms X us) _ e
    intro j
    cases j using Fin.cases with
    | zero => exact c
    | succ j => exact Eight.Multi.greenClean (k j)

theorem replay (r : Shift.Order p Y w) (b : Has P) (c : Clean P)
    (ok : TreeLegal t xs) (all : ∀ T ∈ xs, Remain p Y w .twin T ∧ ¬ E (real P) T) :
    ∃ ys, TreeLegal (t+(P.nodes.length+1)) ys ∧ ys.length = xs.length ∧
      ∀ U ∈ ys, ∃ (i : Form w P) (T : Small.Bi), U = real i.out ∧ T ∈ xs ∧
        Same i.old (raw (view T)) := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons T xs ih =>
    have h := all T (.head _)
    obtain ⟨i,e⟩ := classify r h.1 h.2
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun U m => all U (.tail _ m))
    rw [show t+1+(P.nodes.length+1) = t+(P.nodes.length+1)+1 by omega] at leg
    refine ⟨real i.out::ys,⟨?_,?_,leg⟩,by simp [len],?_⟩
    · have le := EChain.mono e.1
      rw [DModel.size h.1.1.1.1.1.1.1] at le
      exact (fee i).trans (Nat.add_le_add_right (le.trans ok.1) _)
    · intro U m cmp
      obtain ⟨j,Z,rfl,mem,f⟩ := each U m
      have d := reflect r.payload b c (i:=i) (j:=j) ((NativeBranches.exact ..).mpr cmp)
      have sub := (NativeBranches.exact ..).mp (into e.2 (into d f.1))
      exact ok.2.1 Z mem (ProfileTrees.law.trans (DModel.original h.1.1.1.1.1.1.1).1
        (ProfileTrees.law.trans sub (DModel.original (all Z (.tail _ mem)).1.1.1.1.1.1.1).2))
    intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨i,T,rfl,.head _,e⟩
    obtain ⟨j,Z,u,mem,f⟩ := each U m
    exact ⟨j,Z,u,.tail _ mem,f⟩

#print axioms lowClean
#print axioms classify
#print axioms replay
end TreeThree.Twin
