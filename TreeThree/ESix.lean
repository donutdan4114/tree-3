import TreeThree.EReplay
import TreeThree.EPrelude
import TreeThree.EChain

/-! From fourteen fourth moves after E₀ to six. For each discarded row
we play fifteen preparatory trees in D, then a three-copy simulation.
At worst three short pure trees each consume only one of their copies. -/
namespace TreeThree.ESix
open TreeResearch GlobalExchange Small Opening OpeningHC OpeningFour
open EChain EInstances EPrelude
open MultiOrder (W)
open FriedmanOrderBridge (TREE)

private theorem row {Q P : Bi} {a : Obj} (m : Q ∈ targets) (row : Row P Q a)
    (b : Bool) (short : b = false → Q = smallTarget)
    (mixed : b = true → E (edge 1 0) Q) :
    9 + 3 * residual P ≤ score hit D := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 5 (fun T => after hit E₀ T ∧ ¬ E P T)).1
  have no (T) (h : T ∈ xs) {d : Nat} (hd : d ≤ 2) : ¬ E Q (code b d T) := by
    intro e
    exact (all T h).2 (pattern row.1 row.2.1 (all T h).1
      (fun g p => mixedPattern (mixed g) p e) hd e)
  have cap (f : b = false) (T) (h : T ∈ xs) (p : Pure T) : T.n ≤ 3 := by
    apply EReplay.short p
    have n := no T h (d:=0) (by decide)
    rwa [short f,f] at n
  obtain ⟨ys,leg,bound,orig⟩ := EReplay.replay (k:=19) (b:=b) (p:=3) ok
    (fun T h => (all T h).1) (by decide) (fun _ => by decide) cap
  have total := EPrelude.extend m leg (by
    intro U u
    obtain ⟨T,h,d,hd,rfl⟩ := orig U u
    exact ⟨accepts (all T h).1 b hd,avoid (all T h).1 b hd,no T h hd⟩)
  rw [len] at bound
  unfold residual
  omega

theorem discard {P : Bi} (h : P ∈ chains) : 9 + 3 * residual P ≤ score hit D := by
  obtain ⟨Q,m,a,r⟩ := cases8 h
  rcases r.2.2 with eq|e
  · exact row m r false (fun _ => eq) (by simp)
  · exact row m r true (by simp) (fun _ => e)

def six := groupJ ++ groupK ++ groupL

theorem length : six.length = 6 := rfl

theorem partition {P : Bi} : P ∈ menu ↔ P ∈ chains ∨ P ∈ six := by
  simp only [menu,six,List.mem_append,or_assoc]

theorem remaining :
    score hit E₀ ≤ score hit D ↔ ∀ P ∈ six, 1 + residual P ≤ score hit D := by
  rw [OpeningFour.split]
  constructor
  · exact fun h P m => h P (partition.mpr (.inr m))
  · intro h P m
    rcases partition.mp m with c|s
    · have := discard c
      omega
    exact h P s

theorem oneOpening (h : ∀ P ∈ six, 1 + residual P ≤ score hit D) :
    TREE 3 = 3 + score OpeningLift.anyTree D ∧ TREEn.u 0 = 4 + score (Front.allow 0) D :=
  OpeningTwo.ifD (remaining.mpr h)

noncomputable def bestFrom : List Bi → Nat
  | [] => 0
  | P::ps => max (1 + residual P) (bestFrom ps)

theorem bestLe {n : Nat} {ps : List Bi} : bestFrom ps ≤ n ↔ ∀ P ∈ ps, 1 + residual P ≤ n := by
  induction ps with
  | nil => simp [bestFrom]
  | cons P ps ih => rw [bestFrom,Nat.max_le,ih,List.forall_mem_cons]

theorem colour : W 0 = 4 + max (score hit D) (bestFrom six) := by
  rw [OpeningTwo.wPair]
  congr 1
  apply Nat.le_antisymm
  · refine Nat.max_le.mpr ⟨Nat.le_max_left ..,(OpeningFour.split _).mpr ?_⟩
    intro P m
    rcases partition.mp m with c|s
    · have := discard c
      exact Nat.le_trans (by omega : 1 + residual P ≤ score hit D) (Nat.le_max_left ..)
    exact bestLe.mp (Nat.le_max_right _ (bestFrom six)) P s
  · refine Nat.max_le.mpr ⟨Nat.le_max_left ..,bestLe.mpr ?_⟩
    intro P s
    exact (OpeningFour.split _).mp (Nat.le_max_right _ (score hit E₀)) P (partition.mpr (.inr s))

#print axioms discard
#print axioms remaining
#print axioms colour
#print axioms oneOpening
end TreeThree.ESix
