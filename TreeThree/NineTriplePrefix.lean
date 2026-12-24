import TreeThree.NineTripleOrder

/-! Three new opening moves consume turns nine to eleven. All have
at least three sides, and none enters the three-arm path code. -/
namespace TreeThree.NineTriple
open TreeResearch NativeBranches FundingShapes EJ
open T5 (frame arms forkTop)
open DPrelude (green)
open Greens (gs)
open EightCover (three two)
open MixedOrder (Fits main larger frameMatch)
open EightGreen (shortMatch noTag)
open Nine (Allowed)
open Shift (Payload)

variable {p Y : Small.Bi} {w z T X : Bi} {n : Nat} {xs : Fin n → Bi}

def doubles := arms (green 1) (two (green 1) (leaf C))
def split := three forkTop
def front (z : Bi) := [frame z (gs 4), frame z doubles, frame z split]

theorem doublesClear (i) : ¬ Has (doubles i) := by
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact Eight.stem
  · exact Eight.stem
  exact Eight.green

theorem splitClear (i) : ¬ Has (split i) := by
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact EightChain.forkClear
  all_goals exact Eight.green

theorem frontValid (r : Shift.Order p Y w) (m : T ∈ front (unary B w)) :
    Allowed p Y w (real T) := by
  simp only [front,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact NineCover.valid r .gggg
  · exact NineTime.pure r doublesClear
  exact NineTime.pure r splitClear

theorem noDouble (X : Bi) : ¬ Fits doubles (three X) := by
  rintro ⟨f,inj,sub⟩
  have fixed (i : Fin 3) (a : (doubles i).nodes.length = 2) : f i = 0 := by
    have h := EChain.mono (sub i)
    rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) (f i) with e|e|e
    · exact e
    all_goals
      rw [a,e] at h
      exact absurd h (by decide : ¬ 2 ≤ 1)
  exact absurd (inj ((fixed 0 rfl).trans (fixed 1 rfl).symm)) (by decide)

theorem noSplit (n : Nat) : ¬ Fits split (wide n) := by
  rintro ⟨f,_,sub⟩
  have h := sub 0
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) (f 0) with e|e|e <;> rw [e] at h
  · exact EJPrelude.noStem (by decide : 1 < 2) (n-3) h
  all_goals exact absurd (EChain.mono h) (by decide : ¬ 3 ≤ 1)

theorem play (s : Payload w) : TreeLegal 9 ((front (unary B w)).map real) := by
  apply transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _)
  refine ⟨?_,?_,?_,?_,?_,by simp,trivial⟩
  · exact (leafSize s 4).le
  · intro T m e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact absurd (frameMatch s.size (noTag doublesClear) e).le (by decide)
    exact absurd (frameMatch s.size (noTag splitClear) e).le (by decide)
  · change (frame (unary B w) doubles).nodes.length ≤ 10
    rw [T5.frameSize s.size]
    decide
  · intro T m e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    subst T
    exact noDouble forkTop (frameMatch s.size (noTag splitClear) e)
  change (frame (unary B w) split).nodes.length ≤ 11
  rw [T5.frameSize s.size]
  decide

theorem frames (m : T ∈ front z) :
    ∃ n, ∃ xs : Fin n → Bi, T = frame z xs ∧ 3 ≤ n := by
  simp only [front,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> exact ⟨_,_,rfl,by decide⟩

theorem frontFree (s : Payload w) (m : T ∈ front (unary B w)) (i : Item w) :
    ¬ Enters T i.after := by
  intro e
  cases i with
  | low _ _ c =>
    obtain ⟨_,xs,rfl,_⟩ := frames m
    exact (ShiftGood.unitClean c).avoid s (into (main xs) e)
  | root =>
    obtain ⟨_,xs,rfl,_⟩ := frames m
    exact larger s.size xs e
  | short _ few lim =>
    obtain ⟨_,xs,rfl,big⟩ := frames m
    have le := (shortMatch s.size lim e).le
    omega
  | many n =>
    simp only [front,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact absurd (frameMatch s.size (noTag (wideClear n)) e).le (by decide)
    · exact noDouble (green (n-3)) (frameMatch s.size (noTag (wideClear n)) e)
    exact noSplit n (frameMatch s.size (noTag (wideClear n)) e)

end TreeThree.NineTriple
