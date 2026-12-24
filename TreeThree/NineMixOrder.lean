import TreeThree.NineMixForms

/-! Every successful match in the new continuation pulls back to
one in the old continuation, including moves interleaved below z. -/
namespace TreeThree.NineMix
open NativeBranches FundingShapes EJ
open Shift (Clean Payload)
open T5 (frame arms pair)
open MixedOrder (Fits main frameEnter)
open Small (E hit)
open DModel (raw view)
open Nine (Allowed)

variable {w X A : Bi} {p q T : Small.Bi} {n : Nat} {xs : Fin n → Bi}

theorem classify (r : Shift.Order p q w) (h : Remain p q w T) :
    ∃ i : Form w, Same i.old (raw (view T)) := by
  have ok := h.1.1.1.1.1.1
  have ban {u : Bi} (e : Same u (raw (view T))) {v : Bi} (no : ¬ E (real v) T) :
      ¬ Enters v u := fun cmp =>
    no (ProfileTrees.law.trans ((NativeBranches.exact ..).mp (into cmp e.1))
      (DModel.original ok).2)
  rcases ShiftClass.classify r h.1.1 with ⟨clear,_⟩|⟨u,e⟩
  · exact ⟨.clean _ (DModel.mark ok) clear,EChain.self _,EChain.self _⟩
  have no := ban e (v:=EightCover.shape (unary B w) .bgg) h.1.2
  have miss := ban e (v:=target (unary B w)) h.2
  cases u with
  | root => exact ⟨.root,e⟩
  | plain xs k =>
    rw [Shift.shape,if_neg (by decide)] at e
    exact ⟨.plain xs k,e⟩
  | twin xs k => exact ⟨.twin xs k (NineTime.few (hasRoot _) k no),e⟩
  | side xs k X b c =>
    exact ⟨.side xs k (NineTime.few b k no) X b c (fun sub f => miss (blueEnter _ sub f)),e⟩

private theorem dive (s : Payload w) (b : Has A) (k : ∀ i, ¬ Has (xs i))
    (e : Enters (Mixed.low A) (frame (unary B w) (arms X xs))) :
    Enters (Mixed.low A) X := by
  obtain ⟨i,d⟩ := MixedLow.dive k e
  cases i using Fin.cases with
  | zero => exact (Eight.tooBig b s.size.le d).elim
  | succ i =>
    cases i using Fin.cases with
    | zero => exact d
    | succ j => exact (k j (into b (into (MixedLow.insert _) d))).elim

private theorem tagLow (s : Payload w) (b : Has A) (k : ∀ i, ¬ Has (xs i))
    (e : Enters (Mixed.low A) (frame (unary B w) (arms (tag X) xs))) :
    Enters A (frame (unary B w) (arms X xs)) := by
  rcases Eight.divePair (dive s b k e) with d|d
  · exact (Eight.tooBig b (X:=leaf B) (by decide) d).elim
  exact into (MixedLow.insert _) (into d
    (rootChild (a:=arms (unary B w) (arms X xs)) (Fin.succ 0)))

private theorem noLow (s : Payload w) (c : Clean X) :
    ¬ Enters (frame (unary B w) xs) (Mixed.low X) :=
  fun e => (EightFour.lowClean c).avoid s (into (main _) e)

theorem reflect (s : Payload w) {i j : Form w} (e : Enters i.out j.out) :
    Enters i.old j.old := by
  cases i with
  | clean X b c =>
    cases j with
    | clean => exact MixedLow.reflect e
    | root | twin => exact into (MixedLow.insert _) e
    | plain ys k => exact (lowPackage b k (dive s b fixedClear e)).elim
    | side ys k _ _ _ _ _ => exact tagLow s b k e
  | root =>
    cases j with
    | clean _ _ c => exact ((EightFour.lowClean c).avoid s e).elim
    | root => exact e
    | plain | side | twin => exact main _
  | plain xs k =>
    cases j with
    | clean _ _ c => exact (noLow s c e).elim
    | root => exact (MixedOrder.larger s.size _ e).elim
    | plain ys l =>
      exact packageOrder k l (blueMatch s (packageBlue xs) (.inl (packageClean l)) fixedClear e).1 _
    | twin ys l _ =>
      exact (blueMiss s (packageBlue xs) (blueMatch s (packageBlue xs) (.inr rfl) l e).1).elim
    | side ys l _ Y _ c avoid =>
      obtain ⟨d,f⟩ := blueMatch s (packageBlue xs) (.inl (tagClean c)) l e
      exact (avoid (reduce (into (main xs) d)) f).elim
  | twin xs k _ =>
    cases j with
    | clean _ _ c => exact (noLow s c e).elim
    | root | twin => exact e
    | plain ys l =>
      exact ((packageClean l).avoid s
        (blueMatch s (hasRoot _) (.inl (packageClean l)) fixedClear e).1).elim
    | side ys l _ Y _ c _ =>
      exact ((tagClean c).avoid s (blueMatch s (hasRoot _) (.inl (tagClean c)) l e).1).elim
  | side xs k _ X b c _ =>
    cases j with
    | clean _ _ d => exact (noLow s d e).elim
    | root => exact (MixedOrder.larger s.size _ e).elim
    | plain ys l =>
      exact (bluePackage b l
        (blueMatch s (tagBlue X) (.inl (packageClean l)) fixedClear e).1).elim
    | twin ys l _ =>
      exact (blueMiss s (tagBlue X) (blueMatch s (tagBlue X) (.inr rfl) l e).1).elim
    | side ys l _ Y _ d _ =>
      obtain ⟨cmp,f⟩ := blueMatch s (tagBlue X) (.inl (tagClean d)) l e
      exact blueEnter _ (blueReflect cmp) f

#print axioms classify
#print axioms reflect
end TreeThree.NineMix
