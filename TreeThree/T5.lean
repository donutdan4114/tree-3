import TreeThree.T5Front

/-! From either of the two fourth moves, there is a preliminary play
through turn 2^33 + 1, followed by any legal continuation avoiding both
fourth moves. All tree comparisons use meet-preserving embeddings. -/
namespace TreeThree.T5
open NativeBranches FundingShapes
open TreeResearch GlobalExchange
open Small (E)
open DGoal (F L Eligible Safe)
open EJPrelude (M blocker)
open OpeningAD (first second)
open DPrelude (green)

private theorem check {x y : Bi} (h : Alphabet.fits (Patterns.realize x) (Patterns.realize y) = false) :
    ¬ Enters x y := by
  rw [Patterns.realize_eq,Patterns.realize_eq] at h
  exact fun e => Bool.false_ne_true (h.symm.trans (Alphabet.fits_iff.mpr ((NativeBranches.exact ..).mp e)))

private theorem pos {x y : Bi} (h : Alphabet.fits (Patterns.realize x) (Patterns.realize y) = true) :
    Enters x y := by
  rw [Patterns.realize_eq,Patterns.realize_eq] at h
  exact (NativeBranches.exact ..).mpr (Alphabet.fits_iff.mp h)

def forkTop := fork C (leaf C) (leaf C)
def starTop := graft C (fun _ : Fin 3 => leaf C)

theorem chain : Setup F L forkTop (M 2) (green 3) := by
  constructor
  · rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
  · rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
  · rfl
  · rfl
  · exact ⟨check (by decide +kernel),check (by decide +kernel),check (by decide +kernel)⟩
  · exact ⟨check (by decide +kernel),check (by decide +kernel),check (by decide +kernel)⟩
  · exact pos (by decide +kernel)
  · exact EJ.hasRoot _
  exact Nat.le_refl _

theorem stars : Setup L F (green 2) blocker starTop := by
  constructor
  · rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
  · rw [←Patterns.realize_eq]; exact Alphabet.fits_iff.mp (by decide +kernel)
  · rfl
  · rfl
  · exact ⟨check (by decide +kernel),check (by decide +kernel),check (by decide +kernel)⟩
  · exact ⟨check (by decide +kernel),check (by decide +kernel),check (by decide +kernel)⟩
  · exact pos (by decide +kernel)
  · exact EJ.hasRoot _
  exact Nat.le_refl _

theorem ready {p q : Small.Bi} (side : (p = F ∧ q = L) ∨ (p = L ∧ q = F)) :
    ∃ xs : List Small.Bi, TreeLegal 5 xs ∧ xs.length = 8589934589 ∧
      ∀ T∈xs, Eligible p T ∧ E q T := by
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact liftReady chain
  exact liftReady stars

theorem common {p : Small.Bi} (side : p = F ∨ p = L) :
    8589934589 + peak 8589934594 Safe ≤ DFour.residual p := by
  have pick : ∃ q, ((p = F ∧ q = L) ∨ (p = L ∧ q = F)) ∧
      ∀ T, Safe T → Eligible p T ∧ ¬ E q T := by
    rcases side with rfl|rfl
    · exact ⟨L,.inl ⟨rfl,rfl⟩,fun _ h => h⟩
    exact ⟨F,.inr ⟨rfl,rfl⟩,fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  obtain ⟨q,which,out⟩ := pick
  obtain ⟨pre,ok,n,marked⟩ := ready which
  obtain ⟨ys,leg,all,len⟩ := (peakSpec 8589934594 Safe).1
  have post : TreeLegal (5 + pre.length) ys := by rw [n]; exact leg
  have joined := DecimalExchange.join ok post (by
    rintro X m Y h ⟨e⟩
    obtain ⟨g⟩ := (marked X m).2
    exact (out _ (all Y h)).2 ⟨e.comp g⟩)
  have h := (peakSpec 5 (Eligible p)).2 _ joined (by
    intro T m
    exact (List.mem_append.mp m).elim (fun h => (marked T h).1) (fun h => (out _ (all T h)).1))
  rw [List.length_append,n,len] at h
  exact h

theorem both : 8589934589 + peak 8589934594 Safe ≤
    min (DFour.residual F) (DFour.residual L) :=
  Nat.le_min.mpr ⟨common (.inl rfl),common (.inr rfl)⟩

/-- Any residual language with a sufficiently cheap code into the shared
suffix fits after either fourth move. Choosing `extra = c - 1` allows up to
`c - 1` additional green ancestors on a code costing `c * T.n`. -/
theorem transfer {t c extra : Nat} {P : Opening.Game} (f : Nat → Small.Bi → Small.Bi)
    (room : c*t + extra ≤ 8589934594)
    (fee : ∀ T, P T → ∀ d < c, (f d T).n ≤ c*T.n + extra)
    (grow : ∀ T, P T → ∀ d e, d < e → e < c → (f d T).n < (f e T).n)
    (reflect : ∀ S, P S → ∀ T, P T → ∀ d < c, ∀ e < c,
      E (f d S) (f e T) → E S T)
    (good : ∀ T, P T → ∀ d < c, Safe (f d T)) :
    8589934589 + c * peak t P ≤ min (DFour.residual F) (DFour.residual L) := by
  obtain ⟨xs,ok,allow,len⟩ := (peakSpec t P).1
  obtain ⟨ys,leg,size,src⟩ := ECopies.replay id f ok allow room fee grow reflect
  rw [List.map_id] at leg
  have h := (peakSpec 8589934594 Safe).2 _ leg (by
    intro Y m
    obtain ⟨T,hT,d,hd,rfl⟩ := src Y m
    exact good T (allow T hT) d hd)
  rw [size,len] at h
  exact (Nat.add_le_add_left h 8589934589).trans both

#print axioms ready
#print axioms common
#print axioms both
#print axioms transfer
end TreeThree.T5
