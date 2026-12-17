import OneFork
import TerminalAssembly
import NativeSheets

namespace FinalLines
open TreeResearch
open ControlledTriple (Triple)
open OneFork (Shape)
open TerminalAssembly (two)
abbrev E (s t : Tree 1) := Nonempty (Embedding s t)

theorem comp {s t u : Tree 1} (st : E s t) (tu : E t u) : E s u := by
  obtain ⟨f⟩ := st; obtain ⟨g⟩ := tu; exact ⟨g.comp f⟩

def pad : Shape → Nat × Nat
  | .path a => (a,0)
  | .fork a b => (a,b)

theorem padded (s : Shape) : E (NativeEndgame.realize s) (NativeEndgame.realize (.fork (pad s).1 (pad s).2)) := by
  apply (NativeEndgame.order ..).mpr
  cases s <;> simp [OneFork.rel,pad]

theorem padWeight (s : Shape) : (pad s).1+(pad s).2≤OneFork.weight s := by
  cases s <;> simp [pad,OneFork.weight] <;> omega

private theorem subNative {u v : List Nat} (h : u.Sublist v) : CombFrontier.native u v=true := by
  induction h with
  | slnil => rfl
  | @cons u v b _ ih =>
    cases u with
    | nil => rfl
    | cons a u => simp [CombFrontier.native,ih]
  | cons₂ b _ ih => simp [CombFrontier.native,ih]

private abbrev ones (n : Nat) := List.replicate n 1

private theorem pairEnter {a b i j k : Nat} (h :
    (a≤i ∧ b≤j) ∨ (a≤i ∧ b≤k) ∨ (a≤j ∧ b≤k)) :
    E (NativeEndgame.realize (.fork a b)) (two (i,j,k)) := by
  unfold E
  rw [NativeEndgame.realize,two,NativeComb.nativeWords,NativeEndgame.word,ChartCore.spineWord]
  apply subNative
  change List.Sublist (ones a ++ 2 :: (ones b ++ [])) (ones i ++ 2 :: (ones j ++ 2 :: (ones k ++ [])))
  simp only [List.append_nil]
  have sub {a b : Nat} (h : a≤b) : (ones a).Sublist (ones b) := (List.replicate_sublist_replicate _).mpr h
  rcases h with ⟨hi,hj⟩|⟨hi,hk⟩|⟨hj,hk⟩
  · exact (sub hi).append ((List.sublist_append_of_sublist_left (sub hj)).cons₂ 2)
  · exact (sub hi).append ((List.sublist_append_of_sublist_right ((sub hk).cons 2)).cons₂ 2)
  · apply List.sublist_append_of_sublist_right
    exact ((sub hj).append ((sub hk).cons₂ 2)).cons 2

theorem twoCannotEnterOne (t : Triple) (s : Shape) : ¬E (two t) (NativeEndgame.realize s) := by
  unfold E
  rw [two,NativeEndgame.realize,NativeComb.nativeWords,ChartCore.spineWord,NativeEndgame.word,←CombFrontier.greedy_exact]
  intro h; have bound := CombReplay.countBound h
  cases s <;> simp [OneFork.word,CombReplay.word,CombReplay.tallOnes,CombReplay.tallSuffix] at bound

/-- A genuine cut in C1 leaves at most one large run on every native two-fork survivor. -/
theorem oneLarge {cut T : Tree 1} {s : Shape} {t : Triple} {j : Nat}
    (a : NativeEndgame.Represents cut s) (b : TerminalAssembly.Represents T t)
    (size : cut.n≤j) (avoids : ¬E cut T) :
    (t.1≤j ∨ t.2.1≤j) ∧ (t.1≤j ∨ t.2.2≤j) ∧ (t.2.1≤j ∨ t.2.2≤j) := by
  have cap := padWeight s
  rw [←NativeEndgame.cost,←a.1] at cap
  have stops : ¬((pad s).1≤t.1 ∧ (pad s).2≤t.2.1 ∨
      (pad s).1≤t.1 ∧ (pad s).2≤t.2.2 ∨ (pad s).1≤t.2.1 ∧ (pad s).2≤t.2.2) :=
    fun h => avoids (comp a.2.1 (comp (padded s) (comp (pairEnter h) b.2.2)))
  omega

theorem disjoint {T U : Tree 1} (ht : TerminalAssembly.TwoForks T) (hu : NativeEndgame.member U) : ¬E T U := by
  obtain ⟨t,a⟩ := ht; obtain ⟨s,b⟩ := hu
  exact fun e => twoCannotEnterOne t s (comp a.2.2 (comp e b.2.1))

def inTag (s v : Shape) : NativeSheets.Tag :=
  match v with
  | .path a => .line 0 a
  | .fork a b => if a<(pad s).1 then .line (1+a) b else .line (1+(pad s).1+b) a

theorem inCost (s v : Shape) : NativeSheets.weight (inTag s v)≤OneFork.weight v := by
  cases v with
  | path a => change a≤1+a; omega
  | fork a b =>
    simp only [inTag]; split
    · change b≤3+a+b; omega
    · change a≤3+a+b; omega

theorem inOrder (s v u : Shape) (le : NativeSheets.below (inTag s v) (inTag s u)) : OneFork.rel v u := by
  cases v <;> cases u <;> simp only [inTag,OneFork.rel] at *
  all_goals (repeat' split at le) <;> simp [NativeSheets.below] at le <;> omega

theorem inRange {s v : Shape} {j : Nat} (cap : OneFork.weight s≤j)
    (avoid : ¬E (NativeEndgame.realize s) (NativeEndgame.realize v)) :
    NativeSheets.Within 0 (j+1) (inTag s v) := by
  have lim := padWeight s
  cases v with
  | path => simp [inTag,NativeSheets.Within]
  | fork a b =>
    have no : ¬ ((pad s).1≤a ∧ (pad s).2≤b) :=
      fun h => avoid (comp (padded s) ((NativeEndgame.order _ _).mpr h))
    simp only [inTag]; split <;> change _<j+1 <;> omega

/-- Keep the varying position explicit, including when the two fixed lengths coincide. -/
inductive Axis | first | middle | last deriving DecidableEq
structure Line where
  axis : Axis
  a : Nat
  b : Nat
  deriving DecidableEq

def Line.point (l : Line) (v : Nat) : Triple := match l.axis with
  | .first => (v,l.a,l.b)
  | .middle => (l.a,v,l.b)
  | .last => (l.a,l.b,v)

theorem along (l : Line) {v u : Nat} (h : v≤u) : ControlledTriple.below (l.point v) (l.point u) := by
  rcases l with ⟨ax,_,_⟩; cases ax <;> simp [Line.point,ControlledTriple.below,OrdinaryQuadrant.below,h]

inductive Location | point (t : Triple) | line (l : Line) (r : Nat) deriving DecidableEq

def locate (j : Nat) (t : Triple) : Location :=
  if j<t.1 then .line ⟨.first,t.2.1,t.2.2⟩ t.1
  else if j<t.2.1 then .line ⟨.middle,t.1,t.2.2⟩ t.2.1
  else if j<t.2.2 then .line ⟨.last,t.1,t.2.1⟩ t.2.2
  else .point t

def Thin (j : Nat) (t : Triple) :=
  (t.1≤j ∨ t.2.1≤j) ∧ (t.1≤j ∨ t.2.2≤j) ∧ (t.2.1≤j ∨ t.2.2≤j)

theorem lineSpec {j t l v} (e : locate j t=.line l v) (thin : Thin j t) :
    l.point v=t ∧ l.a≤j ∧ l.b≤j ∧ j<v := by
  unfold Thin at thin; unfold locate at e
  (repeat' split at e) <;> cases e <;> simp [Line.point] <;> omega

theorem pointSpec {j t u} (e : locate j t=.point u) :
    u=t ∧ t.1≤j ∧ t.2.1≤j ∧ t.2.2≤j := by
  unfold locate at e
  (repeat' split at e) <;> cases e <;> simp <;> omega

#print axioms oneLarge
#print axioms lineSpec
end FinalLines
