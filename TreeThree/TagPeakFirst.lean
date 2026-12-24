import TreeThree.TagPeakMeet

/-! The shapes played at cost t+1 determine the first move of an
optimal Pair or Three play starting at allowance t. -/
noncomputable section
namespace TreeThree.TagPeak
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail : List Trio} {t s b k n m : Nat} {P : Trio → Prop}
variable {i : Fin 3} {u : Bool}
open TrioMore (Pair Three pair triple)
open scoped Classical
open Profile (Ready Present Maxed)
variable {ys : List Trio}

def SameNext (P : Trio → Prop) (s : Nat) (xs ys : List Trio) :=
  ∀ z, P z → cost z = s+1 → (Present Match xs z ↔ Present Match ys z)

/-- Compare extensions to cost s of any two ready choices, possibly
in different schedules having the same next layer. -/
theorem compareTop {u v : Trio}
    (r : Rule P b) (m : Maxed Match cost P s xs) (l : Maxed Match cost P s ys)
    (same : SameNext P s xs ys)
    (h : x ∈ xs) (rx : Ready Match cost xs s x)
    (_g : y ∈ ys) (ry : Ready Match cost ys s y)
    (p : P u) (f : Match x u) (cu : cost u = s)
    (q : P v) (e : Match y v) (cv : cost v = s) :
    Match v u := by
  obtain ⟨a,c,ha,hc,_,both⟩ := witnesses r p
  have step (z) (w : Lift P u z) : Match v z := by
    have sz : cost z = s+1 := w.2.2.trans (congrArg (·+1) cu)
    have no := (m.omittedNext law TrioNext.mono w.1 sz h rx).mp (law.trans f w.2.1)
    obtain ⟨d,mem,v1,v2⟩ := l.initial law q cv.le
    have ready : Ready Match cost ys s d := fun a n t => ry a n (law.trans e (law.trans v1 t))
    exact law.trans v1 ((l.omittedNext law TrioNext.mono w.1 sz mem ready).mpr
      (fun t => no ((same z w.1 sz).mpr t)))
  exact both v (cv.trans cu.symm) (step a ha) (step c hc)

theorem full (r : Rule P b) (m : Maxed Match cost P s xs)
    (h : x ∈ xs) (ready : Ready Match cost xs s x) : cost x = s := by
  have upper := ready x h (law.refl _)
  apply le_antisymm upper
  by_contra! low
  obtain ⟨u,p,f,c⟩ := grow r (m.2.1 x h) (show cost x ≤ s-1 by omega)
  obtain ⟨a,d,⟨q,e,i⟩,⟨w,g,j⟩,no,_⟩ := witnesses r p
  exact no (compareTop r m m (fun _ _ _ => Iff.rfl) h ready h ready
    w (law.trans f g) (by omega) q (law.trans f e) (by omega))

theorem recover (r : Rule P b) (m : Maxed Match cost P s xs) (l : Maxed Match cost P s ys)
    (same : SameNext P s xs ys)
    (h : x ∈ xs) (rx : Ready Match cost xs s x)
    (g : y ∈ ys) (ry : Ready Match cost ys s y) : shape x = shape y := by
  have a := full r m h rx
  have c := full r l g ry
  have e := compareTop r m l same h rx g ry (m.2.1 _ h) (law.refl _) a (l.2.1 _ g) (law.refl _) c
  exact shapeEq.mpr ⟨reverseMatch e (c.trans a.symm),e⟩

theorem headReady (opt : Opt s P (x::xs)) : Ready Match cost (x::xs) s x := by
  intro z mem e
  rcases List.mem_cons.mp mem with rfl|h
  · exact opt.1.1
  exact (opt.1.2.1 z h e).elim

theorem recovery (r : Rule P b) (a : Opt s P (x::xs)) (c : Opt s P (y::ys))
    (same : SameNext P s (x::xs) (y::ys)) : shape x = shape y :=
  recover r a.maxed c.maxed same (.head _) (headReady a) (.head _) (headReady c)

theorem onlyOne (r : Rule P b) (a : Opt s P (x::xs)) :
    Profile.number Match cost (x::xs) s = 1 := by
  have no : xs.countP (fun y => decide (Ready Match cost (x::xs) s y)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro y h e
    have eq := recover r a.maxed a.maxed (fun _ _ _ => Iff.rfl) (.head _) (headReady a)
      (.tail _ h) (of_decide_eq_true e)
    exact a.1.2.1 y h (shapeEq.mp eq).1
  unfold Profile.number
  rw [List.countP_cons,no]
  simp [headReady a]

theorem actual (play : Play Trio.initial (x::xs)) (a : ∀ z ∈ x::xs, Three z)
    (len : (x::xs).length = triple Trio.initial)
    (play' : Play Trio.initial (y::ys)) (a' : ∀ z ∈ y::ys, Three z)
    (len' : (y::ys).length = triple Trio.initial)
    (same : SameNext Three Trio.initial (x::xs) (y::ys)) :
    shape x = shape y :=
  recovery (b:=9) (.inr ⟨rfl,rfl⟩) (ofMaximum (TrioMore.tripleSpec _) play a len)
    (ofMaximum (TrioMore.tripleSpec _) play' a' len') same

/-- The two probes depend only on the proposed first move. Their absence
recognizes it in any optimum, without inspecting the remaining layers. -/
theorem probes (r : Rule P b) (p : P x) :
    ∃ a c, Lift P x a ∧ Lift P x c ∧ ¬ Match a c ∧
      ∀ y ys, Opt (cost x) P (y::ys) →
        (shape y = shape x ↔
          ¬ Profile.Present Match (y::ys) a ∧ ¬ Profile.Present Match (y::ys) c) := by
  obtain ⟨a,c,f,g,d,both⟩ := witnesses r p
  refine ⟨a,c,f,g,d,?_⟩
  intro y ys opt
  rw [←first opt f.1 f.2.2,←first opt g.1 g.2.2]
  constructor
  · intro e
    exact ⟨law.trans (shapeEq.mp e).1 f.2.1,law.trans (shapeEq.mp e).1 g.2.1⟩
  rintro ⟨u,v⟩
  have e := full r opt.maxed (.head _) (headReady opt)
  have m := both y e u v
  exact shapeEq.mpr ⟨m,reverseMatch m e⟩

theorem iffNext (r : Rule P b) (a : Opt s P (x::xs)) (c : Opt s P (y::ys)) :
    shape x = shape y ↔ SameNext P s (x::xs) (y::ys) := by
  refine ⟨?_,recovery r a c⟩
  intro eq z p l
  apply not_iff_not.mp
  rw [← first a p l,← first c p l]
  exact ⟨fun e => law.trans (shapeEq.mp eq).2 e, fun e => law.trans (shapeEq.mp eq).1 e⟩

#print axioms probes
#print axioms iffNext
#print axioms compareTop
#print axioms full
#print axioms recover
#print axioms recovery
#print axioms onlyOne
#print axioms actual
end TreeThree.TagPeak
end
