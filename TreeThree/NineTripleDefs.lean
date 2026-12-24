import TreeThree.NineForms
import TreeThree.NineCoverStats

/-! With the three-arm forest GG,G,G forbidden, every wider pure
forest consists of leaves. Mixed forests have at most two arms. -/
namespace TreeThree.NineTriple
open NativeBranches FundingShapes EJ
open T5 (frame arms)
open DPrelude (green)
open Greens (gs)
open EightChain (plus plusClear)
open MixedOrder (frameEnter)
open Small (E)
open Nine (Allowed)
open DModel (raw view)
open Shift (Clean Payload)
variable {p Y T : Small.Bi} {w z X : Bi} {n : Nat} {xs : Fin n → Bi}

def Remain (p Y : Small.Bi) (w : Bi) (T : Small.Bi) :=
  Allowed p Y w T ∧ ¬ E (real (NineCover.shape (unary B w) .gg_g_g)) T

noncomputable def protect (xs : Fin n → Bi) := fun i => plus (xs i)
def wide (n : Nat) := EightCover.three (green (n-3))

theorem plusBlue (b : Has X) : plus X = X := by
  rw [plus,dif_neg (not_not.mpr b)]

theorem protectClear (c : ∀ i, ¬ Has (xs i)) (i) : ¬ Has (protect xs i) := plusClear (c i)

theorem wideClear (n : Nat) (i) : ¬ Has (wide n i) := by
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact EChain.blue_not_stem _ (n-3)
  all_goals exact Eight.green

inductive Item (w : Bi) where
  | low (X : Bi) (blue : Has X) (clean : Clean X)
  | root
  | short {n} (xs : Fin n → Bi) (few : n ≤ 2)
      (lim : ∀ i, Enters (unary B w) (protect xs i) → Enters (protect xs i) (unary B w))
      (ok : ∀ {p Y}, Shift.Order p Y w → Allowed p Y w (real (frame (unary B w) (protect xs))))
  | many (n : Nat) (big : 3 ≤ n)

def Item.before : Item w → Bi
  | .low X _ _ => X
  | .root => unary B w
  | .short xs _ _ _ => frame (unary B w) xs
  | .many n _ => frame (unary B w) (gs n)

noncomputable def Item.after : Item w → Bi
  | .low X _ _ => unary C X
  | .root => unary B w
  | .short xs _ _ _ => frame (unary B w) (protect xs)
  | .many n _ => frame (unary B w) (wide n)

theorem blueItem (s : Payload w) (b : Has X) (g : Clean X ∨ X = unary B w)
    (c : ∀ i, ¬ Has (xs i)) (few : n ≤ 1) :
    ∃ i : Item w, i.before = frame (unary B w) (arms X xs) := by
  have eq : protect (arms X xs) = arms X (protect xs) := by
    funext j
    cases j using Fin.cases with
    | zero => exact plusBlue b
    | succ j => rfl
  refine ⟨.short (arms X xs) (by omega) ?_ ?_,rfl⟩
  · rw [eq]
    apply EightGreen.armLimit (protectClear c)
    rcases g with a|rfl
    · exact fun e => (a.avoid s e).elim
    exact id
  intro p Y r
  rw [eq]
  exact NineTime.blue r b g (protectClear c) few

theorem leaves (c : ∀ i, ¬ Has (xs i)) (big : 3 ≤ n)
    (miss : ¬ Enters (NineCover.shape z .gg_g_g) (frame z xs)) :
    Same (frame z (gs n)) (frame z xs) := by
  have small (i : Fin n) : (xs i).nodes.length = 1 := by
    by_contra h
    have pos := NineCover.pos (xs i)
    apply miss
    apply frameEnter
    let a : Fin n := Fin.castLE big (0 : Fin 3)
    let f := (Equiv.swap a i) ∘ Fin.castLE big
    have eq : f 0 = i := Equiv.swap_apply_left a i
    refine ⟨f,(Equiv.swap a i).injective.comp (fun {_ _} e =>
      Fin.ext (congrArg (Fin.val (n:=n)) e)),?_⟩
    intro j
    rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
    · rw [eq]
      exact NineCover.greenEdge (c _) (by omega)
    · exact DModel.green (c _)
    exact DModel.green (c _)
  constructor
  · apply frameEnter
    exact ⟨id,Function.injective_id,fun i => DModel.green (c i)⟩
  apply frameEnter
  exact ⟨id,Function.injective_id,fun i => SevenArms.rev (DModel.green (c i)) (small i).symm⟩

theorem classify (r : Shift.Order p Y w) (h : Remain p Y w T) :
    ∃ i : Item w, Same i.before (raw (view T)) := by
  have ok := h.1.1.1.1.1.1
  have ban {u : Bi} (e : Same u (raw (view T))) {v : Bi} (no : ¬ E (real v) T) :
      ¬ Enters v u := fun cmp =>
    no (ProfileTrees.law.trans ((NativeBranches.exact ..).mp (into cmp e.1))
      (DModel.original ok).2)
  rcases ShiftClass.classify r h.1.1 with ⟨clear,_⟩|⟨u,e⟩
  · exact ⟨.low _ (DModel.mark ok) clear,EChain.self _,EChain.self _⟩
  have no := ban e (v:=EightCover.shape (unary B w) .bgg) h.1.2
  have miss := ban e h.2
  cases u with
  | root => exact ⟨.root,e⟩
  | @plain n xs c =>
    rw [Shift.shape,if_neg (by decide)] at e miss
    by_cases few : n ≤ 2
    · exact ⟨.short xs few (fun i d => (EightGreen.noTag (protectClear c) i d).elim)
        (fun r => NineTime.pure r (protectClear c)),e⟩
    have big : 3 ≤ n := by omega
    obtain ⟨a,b⟩ := leaves c big miss
    exact ⟨.many n big,into a e.1,into e.2 b⟩
  | @twin n xs c =>
    obtain ⟨i,eq⟩ := blueItem r.payload (hasRoot _) (.inr rfl) c (NineTime.few (hasRoot _) c no)
    exact ⟨i,by rw [eq]; exact e⟩
  | @side n xs c X b g =>
    obtain ⟨i,eq⟩ := blueItem r.payload b (.inl g) c (NineTime.few b c no)
    exact ⟨i,by rw [eq]; exact e⟩

end TreeThree.NineTriple
