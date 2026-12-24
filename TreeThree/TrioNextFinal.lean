import TreeThree.TrioNextTag

/-! Consequences for the two unframed residual maxima.
The index p is the number of moves already played, starting at zero. -/
namespace TreeThree.TrioNext
open TreeResearch GlobalExchange
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three pair triple)
open Profile (Present)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail ys : List Trio} {t b k n j r : Nat} {P : Trio → Prop}


def Reduced (t k : Nat) (P : Trio → Prop) (pre tail : List Trio) :=
  Paid k t P pre ∧
  ∃ S : Finset (Set Trio),
    (∀ r, r ∈ S ↔ ∃ x, Large k P pre x ∧ shape x = r) ∧
    S.card + (narrowTerms k tail).length = tail.length ∧
    Opt (t+pre.length+S.card) (Small k P pre) (narrowTerms k tail)

def Counted (t : Nat) (P : Trio → Prop) (pre tail : List Trio) :=
  (∀ x, Live P pre x → cost x < t + pre.length) ∧ Lists P pre tail ∧
    ∀ ys, Lists P pre ys → ys.Pairwise (fun x y => ¬ Match x y) → Opt t P (pre++ys)

theorem reduceAt (pr : Prunable P b) (opt : Opt t P (pre++tail))
    (clock : (pre++tail).length + k*(9*k+5) < k*t + (k+1)*pre.length) :
    Reduced t k P pre tail := by
  have h : Paid k t P pre := by
    apply paid pr opt
    rw [List.length_append,Nat.add_mul,one_mul] at clock
    rw [Nat.mul_add k t pre.length]
    omega
  exact ⟨h,h.reduction opt⟩

theorem countAt (pr : Prunable P b) (opt : Opt t P (pre++tail))
    (clock : (pre++tail).length + b ≤ t + 2*pre.length) :
    Counted t P pre tail := by
  rw [List.length_append] at clock
  have h := closed pr opt (by omega)
  exact ⟨fun _ => h.small pr (by omega),h.lists pr (by omega) opt,
    fun _ => h.replace pr (by omega) opt⟩

/-- All but one variable component can be made small after roughly
the first third of the play. By halfway, just count the live shapes. -/
def Windows (t b : Nat) (P : Trio → Prop) (xs : List Trio) :=
  (∀ x ∈ xs, 2*cost x + 1 ≤ t + xs.length + b ∧
    (Wide 4 x → 3*cost x ≤ t + xs.length + 46)) ∧
  ∀ pre tail, xs = pre ++ tail →
    (xs.length + 46 < 2*t + 3*pre.length → Reduced t 2 P pre tail) ∧
    (xs.length + b ≤ t + 2*pre.length → Counted t P pre tail)

theorem windows (pr : Prunable P b) (opt : Opt t P xs) : Windows t b P xs := by
  refine ⟨fun x m => ⟨globalCap pr opt m,fun w => wideCap (k:=2) pr opt m w⟩,?_⟩
  rintro pre tail rfl
  exact ⟨reduceAt (k:=2) pr opt,countAt pr opt⟩

theorem pairWindows (play : Play t xs) (a : ∀ x ∈ xs, Pair x)
    (len : xs.length = pair t) : Windows t 7 Pair xs :=
  windows pairPrune (ofMaximum (TrioMore.pairSpec t) play a len)

theorem tripleWindows (play : Play t xs) (a : ∀ x ∈ xs, Three x)
    (len : xs.length = triple t) : Windows t 9 Three xs :=
  windows triplePrune (ofMaximum (TrioMore.tripleSpec t) play a len)

/-- Concrete thresholds at the allowance of the first residual game. -/
theorem actual (play : Play Trio.initial (pre++tail))
    (a : ∀ x ∈ pre++tail, Three x) (len : (pre++tail).length = triple Trio.initial) :
    (triple Trio.initial < 3*pre.length + 1688849860263888 → Reduced Trio.initial 2 Three pre tail) ∧
    (triple Trio.initial ≤ 2*pre.length + 844424930131958 → Counted Trio.initial Three pre tail) := by
  obtain ⟨h,g⟩ := (tripleWindows play a len).2 pre tail rfl
  unfold Trio.initial at *
  exact ⟨fun _ => h (by omega),fun _ => g (by omega)⟩

#print axioms reduceAt
#print axioms countAt
#print axioms pairWindows
#print axioms tripleWindows
#print axioms actual
end TreeThree.TrioNext
