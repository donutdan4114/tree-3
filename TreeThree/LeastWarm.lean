import TreeThree.LeastBase
import TreeThree.OneSpare

/-! Hold one cover fixed while the remaining arm starts with one
spare vertex. At the minimum starting price a distinct cover with
two minimum middle arms pays for this spare vertex. -/
noncomputable section
namespace TreeThree.LeastUpper
open TreeResearch
open ProfileTrees (E)
open StarWarm (J leaves mapped)
open UnaryWarm (jSize cost3)
open QuadPhase (Trio Match Play cost)
open MarkedCut (mid)

variable {k s n : Nat} {L W T V : Tree 1} {P : Tree 1 → Prop}

private def warmRow (k : Nat) (W T : Tree 1) : Trio := ![W,J k,T]

private theorem warmBack (e : Match (warmRow k W T) (warmRow k W V)) : E T V := by
  have eq (U) : warmRow k W U = TagTail.put ![W,J k,J k] 2 U := by
    funext i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  rw [eq,eq] at e
  exact Second.putCancel e

theorem warm (eq : k = leaves-1) (a : Domain k L P) (ready : Ready k L P s) :
    ∃ ws, Play s ws ∧ 2^(1000*Trio.initial) ≤ ws.length ∧ ∀ x ∈ ws, First k L P x := by
  obtain ⟨us,ok,len,all⟩ := OneSpare.actual eq
  have j : mid k (J k) := JointWarm.mid (by subst k; decide)
  have first {W T} (w : Cover L P W) (t : mid k T) : First k L P (warmRow k W T) := by
    refine ⟨⟨_,_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,w.1,j,t⟩,
      0,(a.good w.1).2,?_⟩
    change L.n < W.n
    rw [w.2]
    omega
  have row {W s} (w : Cover L P W) (fit : L.n+2*(k+3)+2 ≤ s) :
      Play s (us.map (warmRow k W)) := by
    refine mapped (f:=warmRow k W) (i:=W.n+(k+3)) (fun e => warmBack e) ?_ ok
      (by rw [w.2]; omega)
    intro T
    rw [warmRow,cost3,jSize]
    omega
  have valid {W} (w : Cover L P W) : ∀ x ∈ us.map (warmRow k W), First k L P x := by
    intro x m
    obtain ⟨T,l,rfl⟩ := List.mem_map.mp m
    exact first w (all T l)
  rcases ready with ⟨fit,W,w⟩|⟨fit,W,U,w,u,miss⟩
  · exact ⟨_,row w fit,by rw [List.length_map]; exact len,valid w⟩
  refine ⟨warmRow k W (J k) :: us.map (warmRow k U),
    ⟨by rw [warmRow,cost3,jSize,w.2]; omega,?_,row u (by omega)⟩,
    by rw [List.length_cons,List.length_map]; exact len.trans (Nat.le_succ _),
    List.forall_mem_cons.mpr ⟨first w j,valid u⟩⟩
  intro x m e
  obtain ⟨T,l,rfl⟩ := List.mem_map.mp m
  exact miss (((MarkedCut.order (a.good w.1).1 j (all T l)).mp e).1)

theorem early (eq : k = leaves-1) (large : 2^(1000*Trio.initial) ≤ n)
    (small : s ≤ 8*(k+3)) : (k+1)*(s+1)+4*s+3 ≤ n ∧ s < n := by
  have z := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 110 ≤ 1000*Trio.initial by decide)).trans large
  have w := Nat.mul_le_mul_right (s+1) (show k+1 ≤ 2^48 by subst k; decide)
  have l := small.trans (show 8*(k+3) ≤ 2^52 by subst k; decide)
  omega

#print axioms warm
#print axioms early
end TreeThree.LeastUpper
end
