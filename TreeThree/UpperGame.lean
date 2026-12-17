import TreeThree.UpperRaw
import StandardMaximum

/-! Transport a controlled antichain of moves along each successive
residual representation. This step needs reflection in only one direction. -/
namespace TreeThree.Upper
open TreeResearch

def Descent := ∀ {p : Code} {x : Raw} {n : Nat}, Valid p x → cost x ≤ n →
  ∃ q ∈ R p n, Covers p q x

def Sequence (p : Code) (n k : Nat) :=
  ∃ xs : List Raw, Legal Emb cost n xs ∧ (∀ x ∈ xs, Valid p x) ∧ xs.length=k

private theorem lift {xs : List Raw} {n : Nat} {q : Code} {r : Raw → Raw → Prop}
    (h : Legal Emb cost n xs) (reflect : Reflects r)
    (rep : ∀ x∈xs, Represents q r x) :
    ∃ ys, Legal Emb cost n ys ∧ (∀ y ∈ ys, Valid q y) ∧ ys.length=xs.length ∧
      ∀ y∈ys, ∃ x∈xs, r x y := by
  induction xs generalizing n with
  | nil => exact ⟨[],trivial,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,rxy,ok,le⟩ := rep x (.head _)
    obtain ⟨ys,play,v,len,orig⟩ := ih h.2.2 (fun _ hz => rep _ (.tail _ hz))
    refine ⟨y::ys,⟨Nat.le_trans le h.1,?_,play⟩,?_,by rw [List.length_cons,List.length_cons,len],?_⟩
    · intro z hz cmp
      obtain ⟨a,ha,raz⟩ := orig z hz
      exact h.2.1 a ha (reflect rxy raz cmp)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|a
      · exact ok
      · exact v z a
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|a
      · exact ⟨x,.head _,rxy⟩
      obtain ⟨u,hu,ruz⟩ := orig z a
      exact ⟨u,.tail _ hu,ruz⟩

theorem remove (desc : Descent) (p n k) (play : Sequence p n (k+1)) :
    ∃ q ∈ R p n, Sequence q (n+1) k := by
  obtain ⟨xs,h,ok,sz⟩ := play
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨q,mem,r,reflect,rep⟩ := desc (ok x (.head _)) h.1
    obtain ⟨ys,leg,all,len,_⟩ := lift h.2.2 reflect
      (fun y hy => rep y (ok y (.tail _ hy)) (h.2.1 y hy))
    exact ⟨q,mem,ys,leg,all,len.trans (Nat.succ.inj sz)⟩

theorem cap (desc : Descent) {p n k} (h : Sequence p n k) : n+k ≤ B p n :=
  B_upper Sequence (remove desc) h

/-- The remaining proof obligations are semantic descent and the encoding
of the 3-colour trees. No evaluations of the bound occur in this lemma. -/
theorem upperOf (desc : Descent) (bridge : ∀ {xs : List (Tree 3)},
    TreeLegal 1 xs → Sequence three 1 xs.length) :
    StandardTree.TREE 3 + 1 ≤ B three 1 := by
  obtain ⟨⟨xs,good,len⟩,_⟩ := StandardTree.specification 3
  have bound := cap desc (bridge good)
  omega

#print axioms cap
#print axioms upperOf
end TreeThree.Upper
