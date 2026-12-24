import TreeThree.SevenPath
import TreeThree.SevenSpine

/-! One common code on *all* arms missing the forbidden upper extension.
Every middle image accepts padding, carries the full middle marker and
can be compared directly with any other code. -/
noncomputable section
namespace TreeThree.SevenKit
open TreeResearch
open ProfileTrees (E)
open RayShape (bush up chain bushSize)
open StarWarm (graft high more)
open SevenSpine (mark markContains markInto markSize markCancel markAvoid)
open SevenPath (pair split pairHigh splitHigh)
open ArmReplay (stem stemIn)
variable {k i j : Nat} {T U V W L P Q : Tree 1} {f c : Tree 1 → Tree 1}

local notation "A" => (bush (k+1))
local notation "B" => (bush (k+2))
local notation "Z" => (bush (k+3))
local notation "D" => (FullCode.full (k+1) 2)
local notation "G" => (graft (k+1) (chain 1))

def Ok (k : Nat) (T : Tree 1) (j : Nat) := E (bush (k+2)) T → j = 0

structure Kit (k : Nat) (L P Q : Tree 1) (c : Tree 1 → Tree 1) : Prop where
  lh : E (bush (k+2)) L
  ph : E (bush (k+2)) P
  qh : E (bush (k+2)) Q
  fee : ∀ T, ¬ E L T → (c T).n ≤ (k+3)*T.n + ((FullCode.full (k+1) 2)).n + 4
  upper : ∀ T, ¬ E L T → E (bush (k+2)) T → E (bush (k+2)) (c T)
  mid : ∀ T j, ¬ E (bush (k+2)) T → E (FullCode.full (k+1) 2) (c T) ∧ ¬ E (bush (k+2)) (stem (c T) j)
  miss : ∀ T, ¬ E L T → ¬ E (bush (k+3)) (c T) ∧ ¬ E P (c T) ∧ ¬ E Q (c T)
  back : ∀ T U j, ¬ E L T → ¬ E L U → Ok k U j →
      E (c T) (stem (c U) j) → E T U

private theorem skip {j : Nat} (e : E (mark k T) (stem V j)) : E (mark k T) V := by
  induction j with
  | zero => exact e
  | succ j ih => exact ih (SecondLift.branchDive (by decide : 2 ≤ 3) e)

private theorem clean {j : Nat} (h : ¬ E B T) : ¬ E B (stem T j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact fun e => ih (SecondLift.branchDive (by omega) e)

private theorem build (h : 2 ≤ k) (l : E B L) (p : E B P) (q : E B Q)
    (hi : ∀ T, ¬ E L T → E B T → E B (c T) ∧ (c T).n ≤ (k+3)*T.n ∧
      ¬ E Z (c T) ∧ ¬ E P (c T) ∧ ¬ E Q (c T))
    (lo : ∀ T, ¬ E B T → ¬ E B (f T) ∧ (f T).n ≤ (k+3)*T.n)
    (both : ∀ T U, ¬ E L T → ¬ E L U → E (c T) (c U) → E T U)
    (left : ∀ T U, ¬ E B T → ¬ E B U → E (f T) (f U) → E T U)
    (across : ∀ T U, ¬ E B T → ¬ E L U → E (mark k (f T)) (c U) → E T U) :
    ∃ g, Kit k L P Q g := by
  classical
  let g (T : Tree 1) := if E B T then c T else mark k (f T)
  have cleanMid (T) (u : ¬ E B T) : ¬ E B (g T) := by
    rw [show g T = mark k (f T) from if_neg u]
    exact markAvoid h (lo T u).1
  refine ⟨g,l,p,q,?_,?_,?_,?_,?_⟩
  · intro T a
    unfold g
    split_ifs with u
    · have := (hi T a u).2.1
      omega
    rw [markSize]
    have := (lo T u).2
    omega
  · intro T a b
    rw [show g T = c T from if_pos b]
    exact (hi T a b).1
  · intro T j a
    refine ⟨?_,clean (cleanMid T a)⟩
    rw [show g T = mark k (f T) from if_neg a]
    exact markContains _ _
  · intro T a
    by_cases u : E B T
    · rw [show g T = c T from if_pos u]
      exact (hi T a u).2.2
    have b := cleanMid T u
    exact ⟨fun e => b (ProfileTrees.law.trans (more (by omega)) e),
      fun e => b (ProfileTrees.law.trans p e),fun e => b (ProfileTrees.law.trans q e)⟩
  intro T U j a b ok e
  by_cases s : E B U
  · rw [ok s,show g U = c U from if_pos s] at e
    unfold g at e
    split_ifs at e with r
    · exact both _ _ a b e
    exact across _ _ r b e
  by_cases r : E B T
  · have m : E B (g T) := by
      rw [show g T = c T from if_pos r]
      exact (hi T a r).1
    exact (clean (cleanMid U s) (ProfileTrees.law.trans m e)).elim
  rw [show g T = mark k (f T) from if_neg r,show g U = mark k (f U) from if_neg s] at e
  exact left _ _ r s (markCancel (skip e))

theorem path (h : 2 ≤ k) : ∃ c, Kit k G (pair k) (split k) c := by
  obtain ⟨f,info,back⟩ := SevenPath.compile (by omega : 1 ≤ k)
  have small (T) (a : ¬ E B T) : ¬ E G T :=
    fun e => a (ProfileTrees.law.trans (high _ _) e)
  have fee (T) (a : ¬ E G T) := (info T a).2.1.trans (Nat.mul_le_mul_right T.n (Nat.le_succ _))
  refine build (c:=f) (f:=f) h (high _ _) (pairHigh _) (splitHigh _) ?_ ?_ back ?_ ?_
  · exact fun T a b => ⟨(info T a).1.mp b,fee _ a,(info T a).2.2⟩
  · exact fun T a => ⟨fun e => a ((info T (small T a)).1.mpr e),fee T (small _ a)⟩
  · exact fun T U a b => back T U (small _ a) (small _ b)
  exact fun T U a b e => back T U (small _ a) b
    (ProfileTrees.law.trans (markInto _ _) e)

theorem spine (h : 2 ≤ k) : ∃ c, Kit k (up B) G G c := by
  obtain ⟨c,info,back⟩ := SevenSpine.compile h
  refine build (c:=c) (f:=id) h (RayShape.upIn _) (high _ _) (high _ _) ?_ ?_ back
    (fun _ _ _ _ e => e) ?_
  · intro T a _
    obtain ⟨e,m,z,g,_⟩ := info T a
    exact ⟨e,m,z,g,g⟩
  · exact fun T a => ⟨a,Nat.le_mul_of_pos_left _ (by omega)⟩
  exact fun T U _ b => (info U b).2.2.2.2 T

theorem Kit.backPad (p : Kit k L P Q c)
    (a : ¬ E L T) (b : ¬ E L U) (ok : Ok k U j)
    (e : E (stem (c T) i) (stem (c U) j)) : E T U :=
  p.back T U j a b ok (ProfileTrees.law.trans (stemIn _ _) e)

theorem Kit.middle (p : Kit k L P Q c) (a : ¬ E B T) : ¬ E L T :=
  fun e => a (ProfileTrees.law.trans p.lh e)

theorem Kit.omit (p : Kit k L P Q c) (b : ¬ E L T) (ok : Ok k T j) :
    ¬ E Z (stem (c T) j) ∧ ¬ E P (stem (c T) j) ∧ ¬ E Q (stem (c T) j) := by
  by_cases a : E B T
  · rw [ok a]
    exact p.miss T b
  have r := (p.mid T j a).2
  exact ⟨fun e => r (ProfileTrees.law.trans (more (by omega)) e),
    fun e => r (ProfileTrees.law.trans p.ph e),fun e => r (ProfileTrees.law.trans p.qh e)⟩

theorem Kit.large (p : Kit k L P Q c) (b : ¬ E L T) (j : Nat) : E A (stem (c T) j) := by
  apply ProfileTrees.law.trans _ (stemIn _ _)
  by_cases h : E B T
  · exact ProfileTrees.law.trans (more (by omega)) (p.upper T b h)
  exact ProfileTrees.law.trans (FullCode.fullIn (by omega : 0 < k+1) (by decide : 1 ≤ 2))
    (p.mid T 0 h).1

open QuadPhase (Trio Match)
open MixOrder (Both)
open StarTypes (pad)

def row (c : Tree 1 → Tree 1) (x : Trio) : Trio := c ∘ x
def tick (i : Fin 3) (j : Nat) := if i=2 then j else 0

theorem atIndex (c : Tree 1 → Tree 1) (x : Trio) (i : Fin 3) (j : Nat) :
    pad (row c x) j i = stem (c (x i)) (tick i j) := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl

theorem Kit.compare (p : Kit k L P Q c) {x y : Trio}
    (a : ∀ i, ¬ E L (x i)) (b : ∀ i, ¬ E L (y i)) (mid : ¬ E B (y 2))
    (e : Match (pad (row c x) i) (pad (row c y) j)) : Match x y := by
  obtain ⟨f,inj,s⟩ := e
  refine ⟨f,inj,fun u => ?_⟩
  have l := s u
  rw [atIndex,atIndex] at l
  refine p.backPad (a u) (b _) ?_ l
  intro hit
  exact if_neg (show f u ≠ 2 from fun eq => mid (eq ▸ hit))

#print axioms Kit.backPad
#print axioms Kit.middle
#print axioms Kit.omit
#print axioms Kit.large
#print axioms atIndex
#print axioms Kit.compare
#print axioms path
#print axioms spine
end TreeThree.SevenKit
end
