import TreeThree.SixThin

/-! The two code families are incomparable. Low terms get two fixed
three-vertex arms. A marked term gets its full tag and a shortened copy. -/
namespace TreeThree.SixCode
open NativeBranches FundingShapes EJ
open DModel (Obj raw view)
open EChain (tag)
open T5 (Good Setup pair)
open SixThin (thin Uniform down)
open Small (E)

variable {p q Y S T : Small.Bi} {a w z y X : Bi} {x u : Obj}

open Classical in
noncomputable def body (z : Bi) (x : Obj) :=
  if Enters z (raw x) then pair z (thin x) else SafeMark.M (raw x)

theorem size (sz : z.nodes.length = 4) (x : Obj) :
    (body z x).nodes.length ≤ (raw x).nodes.length + 7 := by
  unfold body
  split
  · rw [T5Wide.pairSize sz]
    have le := EChain.mono (down x)
    omega
  exact (SafeMark.size _).le

theorem free (le : Enters (tag 2) z) (x : Obj) : ¬ Enters z (thin x) :=
  fun e => SixThin.tiny x (into le e)

theorem low (sz : (unary B w).nodes.length = 4) (no : ¬ Enters (unary B w) X) :
    ¬ Enters (unary B w) (SafeMark.M X) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,d⟩
  · contradiction
  rw [SafeMark.arms] at d
  split at d
  · exact no d
  have le : (unary B w).nodes.length ≤ 3 := EChain.mono d
  omega

theorem cross (sz : z.nodes.length = 4) :
    ¬ Enters (SafeMark.M X) (pair z (thin x)) := by
  intro e
  obtain ⟨i,d⟩ := forcedDive _ _ _ _ (by decide : 2 < 3) e
  rcases EJPrelude.twoCases i with rfl|rfl
  · have le : (SafeMark.M X).nodes.length ≤ z.nodes.length := EChain.mono d
    rw [SafeMark.size,sz] at le
    omega
  exact SixThin.tiny x (into (SafeMark.contains X) d)

def Ready (z : Bi) (x : Obj) := Enters z (raw x) → Uniform z x

def Allowed (p Y : Small.Bi) (z : Bi) (T : Small.Bi) :=
  Fifth.allowed Small.hit p Y T ∧ ¬ E (real (pair z (tag 1))) T

theorem ready (h : Allowed p Y (unary B w) T) (step : Fifth.Follow p Y)
    (sz : (unary B w).nodes.length = 4) : Ready (unary B w) (view T) := by
  have back := (DModel.original h.1.1.1).2
  apply SixThin.uniform step sz
  · exact fun e => h.1.1.2 (ProfileTrees.law.trans e back)
  · exact fun e => h.1.2 (ProfileTrees.law.trans e back)
  exact fun e => h.2 (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) back)

theorem recover (sz : (unary B w).nodes.length = 4) (le : Enters (tag 2) (unary B w))
    (hx : Ready (unary B w) x) (hu : Ready (unary B w) u)
    (e : Enters (body (unary B w) x) (body (unary B w) u)) : Enters (raw x) (raw u) := by
  unfold body at e
  split at e <;> rename_i a <;> split at e <;> rename_i b
  · exact SixThin.reflect (hx a) (hu b) (T5Wide.pairOrder sz (free le u) e)
  · exact (low sz b (into (T5Wide.pairMark _ _) e)).elim
  · exact (cross sz e).elim
  exact SafeMark.reflect e

theorem pull (rev : E p (real (unary B a))) (h : DGoal.Eligible p T) :
    Good a (raw (view T)) := by
  have back := (DModel.original h.1).2
  have ok : Opening.after Small.hit OpeningHC.D (real (raw (view T))) := by
    obtain ⟨f⟩ := (DModel.original h.1).1
    exact ⟨fun all => h.1.1 (fun i => (f.label i).symm.trans (all _)),
      fun e => h.1.2.1 (ProfileTrees.law.trans e back),
      fun e => h.1.2.2 (ProfileTrees.law.trans e back)⟩
  obtain ⟨_,l,r⟩ := (EJPrelude.after_iff _).mp ok
  exact ⟨l,r,fun e => h.2 (ProfileTrees.law.trans rev
    (ProfileTrees.law.trans ((NativeBranches.exact ..).mp e) back))⟩

theorem dummy (s : Setup p q a z y) : Good a (tag 2) := by
  have ok := DModel.limitedTag (k:=2) (by decide)
  refine ⟨ok.1,ok.2.1,?_⟩
  intro e
  have le : 4 ≤ 3 := s.forbidden.trans (EChain.mono e)
  omega

theorem good (s : Setup p q a z y) (ok : Good a (raw x)) :
    DGoal.Eligible p (real (body z x)) := by
  unfold body
  split
  · apply T5Short.eligible s (into s.blue (T5Wide.pairMark _ _))
    apply Good.node
    intro i
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact s.tag
    exact ⟨fun e => ok.1 (into e (down _)),fun e => ok.2.1 (into e (down _)),
      fun e => ok.2.2 (into e (down _))⟩
  apply T5Short.eligible s (SafeMark.markerHas _)
  apply Good.node
  intro i
  rw [SafeMark.arms]
  split
  · exact ok
  exact dummy s

theorem separate (s : Setup p q a (unary B w) y) (le : Enters (tag 2) (unary B w))
    (m : X ∈ T5Wide.front (unary B w) y) : ¬ Enters X (body (unary B w) x) := by
  unfold body
  split
  · exact T5Wide.separate s m (free le x)
  next no => exact fun e => low s.size no (into (T5Wide.casesFront s m).2.1 e)

#print axioms recover
#print axioms good
#print axioms separate
end TreeThree.SixCode
