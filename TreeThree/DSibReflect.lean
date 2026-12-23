import TreeThree.DSibTrack

/-! Reflection inside a branch with a common parent for its marks.
A top match at the parent cannot send either of its marker-bearing
arms through the single continuation of an earlier step. -/
namespace TreeThree.DSib
open NativeBranches FundingShapes EJ

def Aligned {m n : Nat} (xs : Fin m → Bi) (ys : Fin n → Bi) :=
  ∃ f : Fin m → Fin n, (∀ i j, f i = f j → i=j) ∧ ∀ i, Enters (xs i) (ys (f i))

theorem strip {m n d e : Nat} {xs : Fin m → Bi} {ys : Fin n → Bi}
    {a : Fin d → Bi} {b : Fin e → Bi}
    (h : Aligned (EJ.join xs a) (EJ.join ys b)) (no : ∀ i j, ¬ Enters (xs i) (b j)) :
    Aligned xs ys := by
  obtain ⟨f,inj,cmp⟩ := h
  have matchAt (i : Fin m) : ∃ j : Fin n, f (i.castAdd d) = j.castAdd e ∧
      Enters (xs i) (ys j) := by
    have hit := cmp (i.castAdd d)
    rw [join_left] at hit
    generalize f (i.castAdd d) = k at hit ⊢
    cases k using Fin.addCases with
    | left j => rw [join_left] at hit; exact ⟨j,rfl,hit⟩
    | right j => rw [join_right] at hit; exact (no i j hit).elim
  let g (i : Fin m) := (matchAt i).choose
  have right (i : Fin m) := (matchAt i).choose_spec
  refine ⟨g,?_,fun i => (right i).2⟩
  intro i j eq
  have same := inj _ _ ((right i).1.trans
    ((congrArg (Fin.castAdd e) eq).trans (right j).1.symm))
  exact Fin.ext (congrArg (Fin.val (n:=m+d)) same)

theorem Track.inside {s x : Bi} (h : Track s x) {m : Nat} {ys ts : Fin m → Bi}
    (a : ∀ i, Item (ys i) (ts i)) (i : Fin (m+1)) : ¬ Enters x (anchored ts i) := by
  intro e
  have cmp := into h.clashHit e
  cases i using Fin.addCases with
  | left j => rw [anchored,join_left] at cmp; exact (a j).misses cmp
  | right j =>
    rw [anchored,join_right] at cmp
    exact notV (into (rootChild (a:=fun j : Fin 2 => if j.val=0 then V else long) 1) cmp)

private theorem pin {m n : Nat} {xs : Fin m → Bi} {ys : Fin n → Bi}
    {i : Fin n} (h : ∀ j, j ≠ i → Free (ys j))
    {f : Fin m → Fin n} (hit : ∀ j, Enters (xs j) (ys (f j))) {j : Fin m}
    (a : Enters V (xs j)) : f j = i := by
  by_contra ne
  exact h _ ne (into a (hit j))

private theorem noBottom {m n : Nat} {ys : Fin n → Bi} {i : Fin n}
    (h : ∀ j, j ≠ i → Free (ys j)) {xs ts : Fin m → Bi} (pos : 0 < m)
    (a : ∀ j, Item (xs j) (ts j))
    (f : Fin (m+1) → Fin n) (inj : ∀ j k, f j = f k → j=k)
    (hit : ∀ j, Enters (anchored ts j) (ys (f j))) : False := by
  let j : Fin m := ⟨0,pos⟩
  have left : f (j.castAdd 1) = i := by
    apply pin h hit
    rw [anchored,join_left]
    exact into (rootChild (a:=fun _ : Fin 1 => V) 0) (a j).contains
  have right : f (Fin.natAdd m (0 : Fin 1)) = i := by
    apply pin h hit
    rw [anchored,join_right]
    exact EChain.self _
  have same := congrArg Fin.val (inj _ _ (left.trans right.symm))
  simp [j] at same
  omega

theorem Track.compare {s x t y : Bi} (a : Track s x) (b : Track t y)
    (cmp : Enters x y) : Enters s t := by
  induction b generalizing s x with
  | bottom pos items =>
    cases a with
    | bottom low parts =>
      rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨j,dive⟩
      · obtain ⟨g,one,h⟩ := strip ⟨f,inj,hit⟩
          (fun i _ e => notV (into (parts i).contains e))
        exact (constructorLaw ..).mpr
          (.inl ⟨rfl,g,one,fun i => (parts i).compare (items (g i)) (h i)⟩)
      exact (Track.inside (.bottom low parts) items j dive).elim
    | step i side u =>
      rcases (constructorLaw ..).mp cmp with ⟨_,f,_,hit⟩|⟨j,dive⟩
      · exact (u.inside items (f i) (hit i)).elim
      exact (Track.inside (.step i side u) items j dive).elim
  | @step n xs ys i rest z ih =>
    have side (j) (ne : j ≠ i) := (rest j ne).2.1
    have dive {s x : Bi} (a : Track s x) (j) (e : Enters x (ys j)) :
        Enters s (graft C xs) := by
      by_cases eq : j=i
      · subst j
        exact into (ih a e) (rootChild i)
      exact (side j eq (into a.contains e)).elim
    cases a with
    | bottom low parts =>
      rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨j,e⟩
      · exact (noBottom side low parts f inj hit).elim
      exact dive (.bottom low parts) j e
    | @step m as bs k h u =>
      rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,hit⟩|⟨j,e⟩
      · have eq := pin side hit u.contains
        apply (constructorLaw ..).mpr
        refine .inl ⟨rfl,f,inj,?_⟩
        intro j
        by_cases on : j=k
        · subst j
          rw [eq]
          exact ih u (eq ▸ hit k)
        have ne : f j ≠ i := fun e => on (inj _ _ (e.trans eq.symm))
        rw [(h j on).1,(rest _ ne).1]
        exact hit j
      exact dive (.step k h u) j e

#print axioms Track.compare
end TreeThree.DSib
