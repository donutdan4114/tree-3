import TreeThree.MixedUpper
import TreeThree.MixedCases

/-! Keep the two strict middle arms unaltered in the last class.
The preceding class instead has a literal minimum and a marked fork.
Only the third slot receives padding. -/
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

inductive Image (M : Tree 1) (c : Tree 1 → Tree 1) (x : Trio) : Trio → Prop
  | low {L U V} : Both x ![L,U,V] → ¬ E A L →
      Image M c x (StarTypes.low B L U V)
  | plain {T U V} : Both x ![T,U,V] → ¬ E D T → ¬ E B U → ¬ E B V →
      Image M c x (StarTypes.low R (c T) U V)
  | fixed {W V} : Both x ![A,V,W] → ¬ E B V →
      Image M c x (upper A (fork D V) W)
  | free {W U V} : Both x ![U,V,W] → ¬ E B U → ¬ E B V →
      (A).n < U.n → (A).n < V.n → ¬ E M U → ¬ E M V → E A U → E A V →
      Image M c x (upper U V W)

theorem choose (h : MixedCases.Kind M x) : ∃ p, Image M c x p := by
  cases h with
  | low a b => exact ⟨_,.low a b⟩
  | plain a b u v => exact ⟨_,.plain a b u v⟩
  | fixed a b => exact ⟨_,.fixed a b⟩
  | free a b h i l r u v w => exact ⟨_,.free a b h i l r u v w⟩

private theorem allD (kit : Kit c) (g : ¬ E D T) (U V j) :
    High D (pad (low R (c T) U V) j) := by
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact kit.big _ g
  · exact guard (T:=U) 0
  exact guard j

private theorem noneB (kit : Kit c) (g : ¬ E D T) (u : ¬ E B U) (v : ¬ E B V) (j) :
    ¬ One B (pad (low R (c T) U V) j) := by
  rintro ⟨i,h⟩
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact kit.mid _ g h
  · exact noUpper (FullCode.fullDegree leaves 6) u 0 h
  exact noUpper (FullCode.fullDegree leaves 6) v j h

private theorem fixedHigh (V W j) : High A (pad (upper A (fork D V) W) j) :=
  upperHigh (ProfileTrees.law.refl _) (fromD (GuardPair.left D V)).1 W j

private theorem fixedOnly (v : ¬ E B V) (W j) :
    ¬ Two B (pad (upper A (fork D V) W) j) :=
  onlyUpper smallA (noUpper (FullCode.fullDegree leaves 2) v 0) W j

theorem Image.avoid (kit : Kit c) (a : Image M c x p) (j) : ¬ Want M (pad p j) := by
  rintro ⟨h,o⟩
  cases a with
  | low _ m => exact (StarTypes.lowFacts m _ _ _ _).1 h
  | plain _ m u v =>
    apply noneB kit m u v j
    rcases o with t|⟨_,i,_,_,b,_⟩
    · exact t.one
    exact ⟨i,b⟩
  | fixed _ v => exact o.elim (fixedOnly v _ _) fun q => tight _ _ _ q.1
  | free _ u v _ _ a b _ _ =>
    exact o.elim (onlyUpper u v _ _) fun q => notMarked u v a b _ _ q.2

theorem Image.reflect (kit : Kit c) (fit : E M D) (a : Image M c x p) (b : Image M c y q)
    (h : Match (pad p j) (pad q k)) : Match x y := by
  cases a with
  | @low L U V l m =>
    have t := (StarTypes.lowFacts m B U V j).2.map h
    cases b with
    | low r n => exact StarTypes.lowCompare (StarWarm.more (Nat.le_succ _)) n l r h
    | plain _ g u v => exact (noneB kit g u v _ t.one).elim
    | fixed _ v => exact (fixedOnly v _ _ t).elim
    | free _ u v _ _ _ _ _ _ => exact (onlyUpper u v _ _ t).elim
  | @plain T U V l m _ _ =>
    have g := (allD kit m U V j).map h
    cases b with
    | low _ n => exact (n (fromD (g 0)).1).elim
    | plain r n _ _ => exact mixedCompare kit m n l r h
    | fixed _ _ => exact (Nat.lt_irrefl (A).n (fromD (g 0)).2).elim
    | free _ _ _ _ _ u _ _ _ => exact (u (ProfileTrees.law.trans fit (g 0))).elim
  | @fixed W V l _ =>
    have mark := (markFixed fit V W j).map h
    cases b with
    | low _ n => exact ((StarTypes.lowFacts n _ _ _ _).1 ((fixedHigh V W j).map h)).elim
    | plain _ g u v =>
      obtain ⟨i,_,_,e,_⟩ := mark
      exact (noneB kit g u v _ ⟨i,e⟩).elim
    | fixed r v => exact fixedCompare v l r h
    | free _ u v _ _ s t _ _ => exact (notMarked u v s t _ _ mark).elim
  | @free W U V l _ _ i s _ _ a ab =>
    cases b with
    | low _ n => exact ((StarTypes.lowFacts n _ _ _ _).1 ((upperHigh a ab W j).map h)).elim
    | plain _ g u v =>
      have one : One B (pad (upper U V W) j) := ⟨2,hasUpper _ _ _ _⟩
      exact (noneB kit g u v _ (one.map h)).elim
    | fixed _ _ => exact (tight _ _ _ ((wide i s W j).map h)).elim
    | free r u v _ _ _ _ _ _ => exact freeCompare u v l r h

#print axioms choose
#print axioms Image.avoid
#print axioms Image.reflect
end TreeThree.MixedDelay
end
