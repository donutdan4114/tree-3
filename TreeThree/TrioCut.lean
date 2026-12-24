import TreeThree.TrioSingle
import TreeThree.TrioReplay

/-! Each late oversized outsider pays for a full replay after pruning.
Two applications force all triples with three nonleaf sides before
those with exactly two, followed by the one-variable phase. -/
namespace TreeThree.Trio
open TreeResearch GlobalExchange NativeBranches FundingShapes
open Eleven (Triple)
open TrioPrune (full half)
open Shift (Payload)
open Small (E)
open Phase (Best)

variable {w : Bi} {t : Nat} {xs : List Small.Bi}

def AllThree (w : Bi) (T : Small.Bi) := Triple w T ∧ E (real (full w)) T
def Both (w : Bi) (T : Small.Bi) := Pair w T ∧ E (real (half w)) T

theorem avoidIdeal (P : Bi) (T U : Small.Bi) (e : E T U)
    (h : ¬ E (real P) U) : ¬ E (real P) T := fun m => h (ProfileTrees.law.trans m e)

theorem affordable {A L : Small.Bi → Prop} {P : Bi} (big : 25 ≤ t)
    (inside : Inside A (fun U => ¬ E (real P) U) = L)
    (prune : ∀ {T j}, A T → E (real P) T → 11 ≤ j → j ≤ T.n →
      ∃ us, TreeLegal j us ∧ j-10 ≤ us.length ∧
        ∀ U ∈ us, A U ∧ E (real P) U ∧ E U T)
    (replay : ∀ {T j ys}, 25 ≤ j → L T → TreeLegal j (T::ys) →
      (∀ U ∈ ys, A U) → Replace j L ys) :
    Affordable t A (fun U => ¬ E (real P) U) := by
  intro pre y rest play all len before small x mem later
  by_contra! large
  let j := t + pre.length
  have lo : 25 ≤ j := by omega
  have low : L y := by
    rw [←inside]
    exact ⟨all _ (List.mem_append_right _ (.head _)),small⟩
  obtain ⟨front,post,cross⟩ := splitLegal play
  obtain ⟨ys,ok,size,each⟩ := replay lo low post
    (fun U m => all _ (List.mem_append_right _ (.tail _ m)))
  rw [←inside] at each
  obtain ⟨us,yes,enough,keep⟩ := prune (j:=j)
    (all _ (List.mem_append_right _ (.tail _ mem))) (Classical.byContradiction later)
    (by omega) large.le
  have joined := DecimalExchange.join yes (relax ok (Nat.add_le_add_left enough j)) (by
    intro U a V b hit
    exact (each V b).2 (ProfileTrees.law.trans (keep U a).2.1 hit))
  have game := DecimalExchange.join front joined (by
    intro U a V b hit
    rcases List.mem_append.mp b with k|k
    · exact cross U a x (.tail _ mem) (ProfileTrees.law.trans hit (keep V k).2.2)
    exact before U a (avoidIdeal P U V hit (each V k).2))
  have cap := (peakSpec t A).2 _ game (by
    intro V b
    rcases List.mem_append.mp b with f|f
    · exact all V (List.mem_append_left _ f)
    rcases List.mem_append.mp f with k|k
    · exact (keep V k).1
    exact (each V k).1)
  simp only [List.length_append,List.length_cons] at cap len
  omega

theorem cut (s : Payload w) (big : 25 ≤ t) (opt : Best t (Triple w) xs) :
    ∃ pre tail, xs = pre ++ tail ∧ Best t (AllThree w) pre ∧
      Best (t + peak t (AllThree w)) (Pair w) tail := by
  have cost := affordable big (pairIff s) (TrioPrune.reserve s) (replayPair s)
  exact Phase.cut (avoidIdeal _) cost (by funext T; simp [Outside,AllThree])
    (pairIff s) (pairExtend s) opt

theorem cutPair (s : Payload w) (big : 25 ≤ t) (opt : Best t (Pair w) xs) :
    ∃ pre tail, xs = pre ++ tail ∧ Best t (Both w) pre ∧
      Best (t + peak t (Both w)) (Single w) tail := by
  have cost := affordable big (singleIff s) (by
    intro T j g e lo hi
    rw [←pairIff s] at g
    obtain ⟨us,ok,n,each⟩ := TrioPrune.reserveHalf s g.1 e lo hi
    refine ⟨us,ok,n,?_⟩
    intro U m
    obtain ⟨h,p,q⟩ := each U m
    rw [←pairIff s]
    exact ⟨⟨h,avoidIdeal _ U T q g.2⟩,p,q⟩) (replaySingle s)
  exact Phase.cut (avoidIdeal _) cost (by funext T; simp [Outside,Both])
    (singleIff s) (singleExtend s) opt

#print axioms affordable
#print axioms cut
#print axioms cutPair
end TreeThree.Trio
