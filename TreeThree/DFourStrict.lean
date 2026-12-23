import TreeThree.DFourLift

/-! No short fourth move can win the colour game. The fifteen rows are
also pairwise incomparable, so that enlargement alone cannot remove any. -/
namespace TreeThree.DFour
open TreeResearch GlobalExchange Small Opening Alphabet
open OpeningHC (D)

private theorem delay {xs : List Bi} {k : Nat} (ok : TreeLegal k xs) :
    TreeLegal (k+1) xs := by
  induction xs generalizing k with
  | nil => trivial
  | cons x xs ih => exact ⟨Nat.le.step ok.1,ok.2.1,ih ok.2.2⟩

/-- Insert a proper extension at the front and keep the old move. -/
theorem insert {A : Game} {p q : Bi} (size : p.n ≤ 5) (legal : after A D p)
    (enters : E p q) (strict : p.n < q.n) :
    1 + nextAt A p ≤ nextAt A q := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 5 (fun T => after A D T ∧ ¬ E p T)).1
  have play : TreeLegal 5 (p::xs) := ⟨size,fun _ m => (all _ m).2,delay ok⟩
  have cap := (peakSpec 5 (fun T => after A D T ∧ ¬ E q T)).2 _ play (by
    intro T m
    rcases List.mem_cons.mp m with rfl|m
    · refine ⟨legal,?_⟩
      rintro ⟨e⟩
      exact Nat.not_le_of_gt strict (NativeChildren.finiteInjection e.f (fun _ _ => e.inj))
    refine ⟨(all _ m).1,?_⟩
    obtain ⟨f⟩ := enters
    rintro ⟨g⟩
    exact (all _ m).2 ⟨g.comp f⟩)
  rw [List.length_cons,len] at cap
  unfold nextAt
  omega

theorem short {p : Bi} (size : p.n < 4) (legal : after hit D p) :
    1 + residual p < score hit D := by
  obtain ⟨q,m,e⟩ := cover size.le legal
  have h : 1 + residual p ≤ residual q :=
    insert (A:=hit) (by omega) legal e (by rw [(valid m).1]; exact size)
  have hi := (split _).mp (Nat.le_refl _) q m
  omega

private def test : List Bi → Bool
  | [] => true
  | x::xs => xs.all (fun y => !fits x y && !fits y x) && test xs

private theorem checked {L : List Bi} (h : test L = true) :
    L.Pairwise (fun x y => ¬ E x y ∧ ¬ E y x) := by
  induction L with
  | nil => exact .nil
  | cons x xs ih =>
    rw [test,Bool.and_eq_true] at h
    refine .cons ?_ (ih h.2)
    intro y mem
    have a := List.all_eq_true.mp h.1 _ mem
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,fits_iff] at a
    exact ⟨fun e => a.1 (fits_iff.mpr e),fun e => a.2 (fits_iff.mpr e)⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000 in
theorem antichain : menu.Pairwise (fun x y => ¬ E x y ∧ ¬ E y x) :=
  checked (by decide +kernel)

#print axioms short
#print axioms antichain
end TreeThree.DFour
