import TreeThree.MixedImage
import TreeThree.PrefixReplay

/-! Cost of the four encodings before and after the unary copies. -/
noncomputable section
namespace TreeThree.MixedDelay
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize up)
open FullCode (full)
open GuardPair (fork forkSize forkBig)
open ArmReplay (stem stemSize stemIn stemCancel)
open StarWarm (leaves)
open StarSpare (High)
open StarTypes (One Two Large low pad)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open MixOrder (Both)
variable {M N T U V W L T' U' V' W' : Tree 1} {x y p q : Trio}
  {j k : Nat} {c : Tree 1 → Tree 1}

local notation "A" => (bush leaves)
local notation "B" => (bush (leaves+1))
local notation "D" => (full leaves 2)
local notation "R" => (full leaves 6)

private theorem legalMap (ok : Three x) (e : Match x y) : Three y := by
  obtain ⟨f,inj,h⟩ := e
  intro i
  obtain ⟨k,rfl⟩ := Finite.surjective_of_injective inj i
  exact (ok k).trans (ProfileTrees.mono (h k))

theorem Image.eligible (kit : Kit c) (a : Image M c x p) (ok : Three x) : Three p := by
  have hi : 3 ≤ (A).n := by rw [bushSize]; decide
  cases a with
  | low l _ =>
    have s := legalMap ok l.1
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact s 0
    · exact forkBig _ _
    exact forkBig _ _
  | plain _ m _ _ =>
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact hi.trans (fromD (kit.big _ m)).2.le
    · exact forkBig _ _
    exact forkBig _ _
  | fixed _ _ =>
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact hi
    · exact forkBig _ _
    exact forkBig _ _
  | free _ _ _ l r _ _ _ _ =>
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact hi.trans l.le
    · exact hi.trans r.le
    exact forkBig _ _

private theorem lowCost (T U V W) : cost (low T U V W) = U.n+V.n+W.n + 2*T.n+2 := by
  change U.n+(fork T V).n+(fork T W).n = _
  rw [forkSize,forkSize]
  omega

private theorem upCost (U V W) : cost (upper U V W) = U.n+V.n+W.n+(B).n+1 := by
  change U.n+V.n+(fork B W).n = _
  rw [forkSize]
  omega

theorem Image.bound (kit : Kit c) (a : Image M c x p) :
    cost p ≤ copies*cost x + copies := by
  have h := Nat.le_mul_of_pos_left (cost x) positive
  obtain ⟨m,u,v⟩ := fee
  cases a with
  | low l _ =>
    rw [lowCost]
    have := l.price
    omega
  | @plain T U V l n _ _ =>
    have c1 := kit.size T n
    have c2 := Nat.le_mul_of_pos_left U.n positive
    have c3 := Nat.le_mul_of_pos_left V.n positive
    rw [lowCost,l.price,Nat.mul_add copies,Nat.mul_add copies]
    omega
  | fixed l _ =>
    rw [upCost,forkSize]
    have := l.price
    omega
  | free l _ _ _ _ _ _ _ _ =>
    rw [upCost]
    have := l.price
    omega

variable {s t : Nat} {xs : List Trio}

theorem replay {b : Nat} (eq : copies = b) (kit : Kit c) (fit : E M D) (ok : Play s xs)
    (has : ∀ x ∈ xs, MixedCases.Kind M x)
    (room : b*s+2*b ≤ t) :
    ∃ ys, Play t ys ∧ ys.length = b*xs.length ∧
      ∀ y ∈ ys, ∃ z ∈ xs, ∃ p, Image M c z p ∧ ∃ j, y = pad p j := by
  exact PrefixReplay.replay (I:=Image M c) (fun h => h.bound kit)
    (fun h r e => h.reflect kit fit r e) eq ok (fun x m => choose (has x m)) room

#print axioms positive
#print axioms Image.eligible
#print axioms Image.bound
#print axioms replay
end TreeThree.MixedDelay
end
