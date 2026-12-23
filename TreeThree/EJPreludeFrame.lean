import TreeThree.EJPreludeMarker

/-! The preliminary J trees have a single branching vertex. Its
children are zero markers of various lengths and green leaves.
One optional unary green vertex sits above the branch point. -/
namespace TreeThree.EJPrelude
open NativeBranches FundingShapes
open Small (hit)
open Opening (after)
open OpeningHC (D)
open EChain (tag)
open OpeningAD (first second)

/-- p counts all zero arms, q the nonterminal ones, r the extra green
leaves, and k the extra length of the first nonterminal arm. -/
structure Frame where
  top : Bool
  p : Nat
  q : Nat
  r : Nat
  k : Nat

def Frame.n (s : Frame) := s.p + s.r
def Frame.long (s : Frame) (i : Nat) := if i=0 then s.k else 0
def Frame.arm (s : Frame) (i : Fin s.n) :=
  if i.val < s.q then M (s.long i.val) else if i.val < s.p then leaf B else leaf C
def Frame.mid (s : Frame) := graft C s.arm
def Frame.tree (s : Frame) := if s.top then unary C s.mid else s.mid

def Frame.Good (s : Frame) :=
  3 ≤ s.p ∧ s.q ≤ s.p ∧ (4 ≤ s.p ∨ 0 < s.r ∨ 3 ≤ s.q)

instance (s : Frame) : Decidable s.Good := by unfold Frame.Good; infer_instance

private theorem minDegree {s : Frame} (h : s.Good) : 1 < s.n := by
  have := h.1
  unfold Frame.n
  omega

private theorem blue {s : Frame} (i : Fin s.n) (lo : i.val < s.p) :
    Enters (leaf B) (s.arm i) := by
  rw [Frame.arm,if_pos lo]
  split
  · exact (constructorLaw ..).mpr (.inl ⟨rfl,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩)
  exact EChain.self _

private theorem noWide {m : Nat} {xs : Fin m → Bi} {c : Fin 2}
    (low : 1 < m) (s : Frame) (i : Fin s.n) : ¬ Enters (graft c xs) (s.arm i) := by
  rw [Frame.arm]
  split
  · exact noMarker low _
  split <;> intro cmp <;>
    obtain ⟨j,_⟩ := forcedDive _ _ _ _ (by omega : 0 < m) cmp <;> exact j.elim0

private theorem noBlue {m : Nat} {xs : Fin m → Bi}
    (low : 0 < m) (bad : ∀ k, ¬ Enters (graft B xs) (M k)) (s : Frame) :
    ¬ Enters (graft B xs) s.mid := by
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨eq,_⟩|⟨i,into⟩
  · contradiction
  rw [Frame.arm] at into
  split at into
  · exact bad _ into
  split at into <;> obtain ⟨j,_⟩ := forcedDive _ _ _ _ low into <;> exact j.elim0

theorem valid {s : Frame} (h : s.Good) :
    after hit D (real s.tree) ∧ ¬ Enters blocker s.tree := by
  have a : after hit D (real s.mid) := by
    apply (after_iff _).mpr
    refine ⟨?_,noBlue (by decide) (fun k => ((after_iff _).mp (markerAfter k)).2.1) s,
      noBlue (by decide) (fun k => ((after_iff _).mp (markerAfter k)).2.2) s⟩
    have lo := minDegree h
    let i : Fin s.n := ⟨0,by omega⟩
    apply GoucherSize.viaChild C s.arm i
    have pos : i.val < s.p := by have := h.1; dsimp [i]; omega
    rw [Frame.arm,if_pos pos]
    split
    · exact ((after_iff _).mp (markerAfter _)).1
    exact ⟨(0 : Fin 1), rfl⟩
  have b : ¬ Enters blocker s.mid := noBlue (by decide) noBlocker s
  rw [Frame.tree]
  split
  · refine ⟨afterStem s.mid a 1,?_⟩
    intro e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨_,dive⟩
    · contradiction
    exact b dive
  exact ⟨a,b⟩

private theorem strip {s : Frame} {T : Bi} (cmp : Enters s.tree T) : Enters s.mid T := by
  rw [Frame.tree] at cmp
  split at cmp
  · have below : Enters s.mid (unary C s.mid) :=
      (constructorLaw ..).mpr (.inr ⟨0,EChain.self _⟩)
    obtain ⟨a⟩ := (NativeBranches.exact ..).mp below
    obtain ⟨b⟩ := (NativeBranches.exact ..).mp cmp
    exact (NativeBranches.exact ..).mpr ⟨b.comp a⟩
  exact cmp

theorem excluded {s : Frame} (h : s.Good) {T : Bi} (ok : Safe T) :
    ¬ Enters s.tree T := by
  intro cmp
  have into := strip cmp
  obtain ⟨g⟩ := (NativeBranches.exact ..).mp into
  have transfer (P : Bi) (ban : ¬Enters P T) (e : Enters P s.mid) : False := by
    obtain ⟨f⟩ := (NativeBranches.exact ..).mp e
    exact ban ((NativeBranches.exact ..).mpr ⟨g.comp f⟩)
  have p := h.1
  have q := h.2.1
  have size : s.n = s.p + s.r := rfl
  by_cases big : 4 ≤ s.p
  · apply transfer four ok.2.1
    let f := Fin.castLE (by omega : 4 ≤ s.n)
    exact (constructorLaw ..).mpr (.inl ⟨rfl,f,fun _ _ eq => Fin.ext
      (congrArg (Fin.val (n:=s.n)) eq), fun i => blue _ (Nat.lt_of_lt_of_le i.isLt big)⟩)
  rcases h.2.2 with impossible|r|q'
  · contradiction
  · apply transfer three ok.2.2.1
    let f := Fin.castLE (by omega : 4 ≤ s.n)
    apply (constructorLaw ..).mpr
    refine .inl ⟨rfl,f,fun _ _ eq => Fin.ext (congrArg (Fin.val (n:=s.n)) eq),?_⟩
    intro i
    split
    · exact blue _ (by have : (f i).val = i.val := rfl; omega)
    have : (f i).val = i.val := rfl
    rw [Frame.arm,if_neg (by omega : ¬(f i).val < s.q),if_neg (by omega : ¬(f i).val < s.p)]
    exact EChain.self _
  · apply transfer triple ok.2.2.2
    let f := Fin.castLE (by omega : 3 ≤ s.n)
    apply (constructorLaw ..).mpr
    refine .inl ⟨rfl,f,fun _ _ eq => Fin.ext (congrArg (Fin.val (n:=s.n)) eq),?_⟩
    intro i
    rw [Frame.arm,if_pos (show (f i).val < s.q from Nat.lt_of_lt_of_le i.isLt q')]
    exact markerMin _

private theorem core {s t : Frame} (h : s.Good) (cmp : Enters s.tree t.tree) :
    (s.top = true → t.top = true) ∧ Enters s.mid t.mid := by
  have wide := minDegree h
  have into := strip cmp
  by_cases top : t.top = true
  · rw [Frame.tree,if_pos top] at into
    obtain ⟨_,dive⟩ := forcedDive _ _ _ _ wide into
    exact ⟨fun _ => top,dive⟩
  rw [Frame.tree,if_neg top] at into
  refine ⟨?_,into⟩
  intro st
  rw [Frame.tree,if_pos st,Frame.tree,if_neg top] at cmp
  rcases (constructorLaw ..).mp cmp with ⟨_,f,_,a⟩|⟨i,dive⟩
  · exact (noWide wide t (f 0) (a 0)).elim
  exact (noWide wide t i (strip (s:=s) (by rw [Frame.tree,if_pos st]; exact dive))).elim

/-- Necessary inequalities permit a very small certificate for each
pair of terms, even for the longest-armed trees. -/
def Frame.Le (s t : Frame) :=
  (s.top = true → t.top = true) ∧ s.n ≤ t.n ∧ s.p ≤ t.p ∧ s.q ≤ t.q ∧
    s.tree.nodes.length ≤ t.tree.nodes.length

instance (s t : Frame) : Decidable (s.Le t) := by unfold Frame.Le; infer_instance

theorem compare {s t : Frame} (h : s.Good) (j : t.Good)
    (cmp : Enters s.tree t.tree) : s.Le t := by
  obtain ⟨top,mid⟩ := core h cmp
  rcases (constructorLaw ..).mp mid with ⟨_,f,inj,a⟩|⟨i,dive⟩
  · refine ⟨top,NativeChildren.finiteInjection f inj,?_,?_,EChain.mono cmp⟩
    · let g := Fin.castLE (Nat.le_add_right s.p s.r)
      have low (i : Fin s.p) : (f (g i)).val < t.p := by
        by_contra high
        have tp := j.2.1
        have c := a (g i)
        rw [Frame.arm.eq_1 t,if_neg (by omega : ¬(f (g i)).val < t.q),if_neg high] at c
        obtain ⟨u⟩ := (NativeBranches.exact ..).mp (blue (s:=s) (g i) i.isLt)
        obtain ⟨v⟩ := (NativeBranches.exact ..).mp c
        exact EChain.blue_not_stem (n:=0) Fin.elim0 0 ((NativeBranches.exact ..).mpr ⟨v.comp u⟩)
      exact NativeChildren.finiteInjection (fun i => ⟨(f (g i)).val,low i⟩)
        (fun i l eq => Fin.ext (congrArg (Fin.val (n:=s.n)) (inj (g i) (g l)
          (Fin.ext (congrArg (Fin.val (n:=t.p)) eq)))))
    · let g := Fin.castLE (Nat.le_trans h.2.1 (Nat.le_add_right s.p s.r))
      have low (i : Fin s.q) : (f (g i)).val < t.q := by
        by_contra high
        have c := a (g i)
        rw [Frame.arm.eq_1 s,if_pos (show (g i).val < s.q from i.isLt),
          Frame.arm.eq_1 t,if_neg high] at c
        have le := EChain.mono c
        rw [markerSize] at le
        split at le <;> change _ + 2 ≤ 1 at le <;> omega
      exact NativeChildren.finiteInjection (fun i => ⟨(f (g i)).val,low i⟩)
        (fun i l eq => Fin.ext (congrArg (Fin.val (n:=s.n)) (inj (g i) (g l)
          (Fin.ext (congrArg (Fin.val (n:=t.q)) eq)))))
  exact (noWide (minDegree h) t i dive).elim

end TreeThree.EJPrelude
