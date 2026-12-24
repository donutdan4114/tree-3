import TreeThree.NineQuadBase
import TreeThree.NineQuadTriple

/-! The first two moves after the twin are a frame with five leaf
sides and a frame with two green edges and two green leaves. -/
namespace TreeThree.NineQuad
open TreeResearch NativeBranches FundingShapes EJ
open T5 (frame arms pair)
open MixedOrder (Fits frameEnter frameMatch main larger)
open Greens (gs)
open Shift (Payload Clean)
open Small (E)

variable {w A X Y z : Bi} {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}
variable {p q : Small.Bi} {T : Bi}

def edges := arms (unary C (leaf C)) (arms (unary C (leaf C)) (gs 2))
def front (z : Bi) := [frame z (gs 5),frame z edges]

theorem edgesClear (j) : ¬ Has (edges j) := by
  cases j using Fin.cases with
  | zero => exact Eight.stem
  | succ i =>
    cases i using Fin.cases with
    | zero => exact Eight.stem
    | succ i => exact Eight.green

theorem play (s : Payload w) : TreeLegal 10 ((front (unary B w)).map real) := by
  have native : Legal Enters (fun t => t.nodes.length) 10 (front (unary B w)) := by
    refine ⟨?_,?_,?_,by simp,trivial⟩
    · dsimp only
      rw [T5.frameSize s.size]; decide
    · intro U m e
      obtain rfl := List.mem_singleton.mp m
      have : 5 ≤ 4 := (frameMatch s.size (EightGreen.noTag edgesClear) e).le
      contradiction
    dsimp only
    rw [T5.frameSize s.size]; decide
  exact transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) native

theorem free (_s : Payload w) (c : ∀ i, ¬ Has (xs i)) : ∀ i, ¬ Enters (unary B w) (xs i) :=
  EightGreen.noTag c

theorem noTwin (s : Payload w) (no : ∀ i, ¬ Enters (unary B w) (xs i)) :
    ¬ E (real (NineCover.shape (unary B w) .twin)) (real (frame (unary B w) xs)) := by
  intro cmp
  obtain ⟨f,_,sub⟩ := frameMatch (xs:=fun _ : Fin 1 => unary B w) s.size no
    ((NativeBranches.exact ..).mpr cmp)
  exact no (f 0) (sub 0)

theorem pure (r : Shift.Order p q w) (c : ∀ i, ¬ Has (xs i)) :
    Remain p q w .twin (real (frame (unary B w) xs)) :=
  ⟨NineTime.pure r c,noTwin r.payload (free r.payload c)⟩

theorem frontValid (r : Shift.Order p q w) (h : T ∈ front (unary B w)) :
    Remain p q w .twin (real T) := by
  rcases List.mem_cons.mp h with rfl|m
  · exact pure r (xs:=gs 5) (fun _ => Eight.green)
  obtain rfl := List.mem_singleton.mp m
  exact pure r edgesClear

theorem frontMark (h : T ∈ front z) : Enters z T := by
  rcases List.mem_cons.mp h with rfl|m
  · exact main _
  obtain rfl := List.mem_singleton.mp m
  exact main _

theorem few (s : Payload w) (h : T ∈ front (unary B w)) (le : n ≤ 3)
    (no : ∀ i, ¬ Enters (unary B w) (xs i)) : ¬ Enters T (frame (unary B w) xs) := by
  intro e
  rcases List.mem_cons.mp h with rfl|m
  · have : 5 ≤ 3 := (frameMatch s.size no e).le.trans le
    contradiction
  obtain rfl := List.mem_singleton.mp m
  have : 4 ≤ 3 := (frameMatch s.size no e).le.trans le
  contradiction

theorem noQuad (s : Payload w) (h : T ∈ front (unary B w)) (c : ∀ i, ¬ Has (xs i)) :
    ¬ Enters T (frame (unary B w) (quad xs)) := by
  intro e
  have no := free s (quadPure c)
  rcases List.mem_cons.mp h with rfl|m
  · have : 5 ≤ 4 := (frameMatch s.size no e).le
    contradiction
  obtain rfl := List.mem_singleton.mp m
  obtain ⟨f,inj,sub⟩ := frameMatch s.size no e
  have forced (i : Fin 4) (d : edges i = unary C (leaf C)) : f i = 0 := by
    have cmp := sub i
    rw [d] at cmp
    cases eq : f i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [eq] at cmp
      exact absurd (EChain.mono cmp) (by decide : ¬ 2 ≤ 1)
  exact absurd (inj ((forced 0 rfl).trans (forced 1 rfl).symm)) (by decide)

noncomputable def Form.out : Form w → Bi
  | .low A _ _ => unary C A
  | .root => unary B w
  | .short xs _ _ => frame (unary B w) (lift xs)
  | .long xs _ => frame (unary B w) (triple xs)
  | .side xs _ _ X _ _ => frame (unary B w) (arms X xs)
  | .twin xs _ _ => frame (unary B w) (quad xs)

theorem sideFree (s : Payload w) (c : ∀ i, ¬ Has (xs i)) (d : Clean X)
    (i) : ¬ Enters (unary B w) (arms X xs i) := by
  cases i using Fin.cases with
  | zero => exact d.avoid s
  | succ i => exact free s c i

theorem valid (r : Shift.Order p q w) (i : Form w) : Remain p q w .twin (real i.out) := by
  cases i with
  | low A b c =>
    have ban := (ShiftGood.unitClean c).avoid r.payload
    refine ⟨⟨ShiftGood.unitLow r c b,?_⟩,?_⟩
    · intro e
      exact ban (into (main _) ((NativeBranches.exact ..).mpr
        (show E (real (EightCover.shape (unary B w) .bgg)) (real _) from e)))
    intro e
    exact ban (into (main _) ((NativeBranches.exact ..).mpr e))
  | root =>
    refine ⟨⟨ShiftGood.valid r .root,?_⟩,?_⟩ <;>
      exact fun e => larger r.payload.size _ ((NativeBranches.exact ..).mpr e)
  | short xs c => exact pure r (liftPure c)
  | long xs c => exact pure r (tripleClear c)
  | side xs c le X b d => exact ⟨NineTime.blue r b (.inl d) c le,noTwin r.payload (sideFree r.payload c d)⟩
  | twin xs c => exact pure r (quadPure c)

theorem fee (s : Payload w) (i : Form w) : i.out.nodes.length ≤ i.old.nodes.length + 2 := by
  cases i with
  | low => rw [Form.out,Form.old,T5.unarySize]; omega
  | root | side => exact Nat.le_add_right _ _
  | short xs _ le => exact liftSize s xs le
  | long xs c =>
    rw [Form.out,Form.old,T5.frameSize s.size,T5.frameSize s.size]
    have := tripleSize c
    omega
  | twin xs => rw [Form.out,Form.old,quadSize s]; omega

theorem separate (s : Payload w) (i : Form w) (h : T ∈ front (unary B w)) :
    ¬ Enters T i.out := by
  cases i with
  | low A b c => exact fun e => (ShiftGood.unitClean c).avoid s (into (frontMark h) e)
  | root =>
    rcases List.mem_cons.mp h with rfl|m
    · exact larger s.size _
    obtain rfl := List.mem_singleton.mp m
    exact larger s.size _
  | short xs c le => exact few s h (le.trans (by decide)) (free s (liftPure c))
  | long xs c => exact few s h (by decide) (free s (tripleClear c))
  | side xs c le X b d => exact few s h (by omega) (sideFree s c d)
  | twin xs c => exact noQuad s h c

end TreeThree.NineQuad
