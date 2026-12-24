import TreeThree.UnaryCube
import TreeThree.UnaryWarm

/-! Two copies of the smaller star fit in the complete tree, but
cannot split across a single spine with small side branches. -/
noncomputable section
namespace TreeThree.Extra
open TreeResearch
open ProfileTrees (E)
open RayShape (node project align child bush up chain bushSize total)
open StarWarm (A B X J more fitsA leaves noSmall)
open UnaryWarm (D aSize bSize jSize dSize ad)
open UnaryCube (Spine)
open FullCode (full fullIn fullDegree spine)
open GuardPair (fork forkSize left)
open MixPair (double pack)
open ArmReplay (stem stemIn stemCancel)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open StarSpare (High)
open StarTypes (Two low pad Kit)
variable {k i j n s : Nat} {T U V W L T' U' V' W' L' : Tree 1} {x y p q : Trio}
  {c : Tree 1 → Tree 1}
local notation "Q" => (full (k+1) 3)
local notation "R" => (full (k+1) 6)
local notation "F" => (double (A k))
local notation "H" => (double R)

theorem first (k : Nat) : E (A k) (full (k+1) 6) :=
  fullIn (by omega : 0 < k+1) (by decide : 1 ≤ 6)

theorem splitIn (hk : 6 ≤ k) : E F R := by
  let f : Fin 2 → Fin (k+1) := fun i => ⟨i,by omega⟩
  apply align f (fun _ _ e => Fin.ext (congrArg (Fin.val (n:=k+1)) e))
  intro i
  rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl <;>
    exact fullIn (by omega : 0 < k+1) (by decide : 1 ≤ 5)

theorem splitMiss (w : Spine k T L) : ¬ E F L := by
  cases w with
  | @build n _ g h a small =>
    clear h a T
    induction n with
    | zero => exact noSmall (by change (A k).n < (F).n; rw [MixPair.doubleSize]; omega)
    | succ n ih =>
      intro e
      rw [spine] at e
      rcases project e with ⟨p,inj,a⟩|⟨i,h⟩
      · obtain ⟨i,b⟩ := Finite.surjective_of_injective inj 0
        have t := a i
        rw [b] at t
        rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl <;>
          exact small 0 t
      rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
      · exact small 0 (ProfileTrees.law.trans (left _ _) h)
      exact ih (g:=fun i => g i.succ) (fun i => small i.succ) h

theorem splitQuiet (hk : 6 ≤ k) :
    ¬ E (B k) F ∧ ¬ E (J k) F ∧ ¬ E (D k) F := by
  have h : UnaryWarm.Quiet k F := UnaryWarm.quietNode (by omega) (by
    intro i
    rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl <;>
      exact UnaryWarm.quietA k)
  refine ⟨h.1,h.2,?_⟩
  intro e
  rcases project e with ⟨f,inj,_⟩|⟨i,l⟩
  · have bad : 3 ≤ 2 := NativeChildren.finiteInjection f (fun _ _ => @inj _ _)
    omega
  have bad : ¬ E (D k) (A k) := noSmall (by rw [aSize,dSize]; omega)
  rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl <;> exact bad l

theorem upperMiss {f : Fin n → Tree 1} (hk : n ≤ k+1)
    (ok : ∀ i, ¬ E (B k) (f i)) : ¬ E (B k) (node f) := by
  intro h
  rcases project h with ⟨p,inj,_⟩|⟨i,l⟩
  · have h : k+2 ≤ n := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  exact ok i l

theorem noFork (hk : 6 ≤ k) (a : ¬ E (B k) T) (b : ¬ E (B k) U) :
    ¬ E (B k) (fork T U) := by
  apply upperMiss (by omega)
  intro i
  rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
  · exact a
  exact b
#print axioms first
#print axioms splitIn
#print axioms splitMiss
#print axioms splitQuiet
#print axioms upperMiss
#print axioms noFork
end TreeThree.Extra
end
