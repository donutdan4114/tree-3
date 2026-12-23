import TreeThree.SevenArms

/-! Separate the shorter copies from the unchanged low trees by
a green double stem over K. The overhead is five nodes in both cases. -/
namespace TreeThree.SevenCode
open NativeBranches FundingShapes EJ SevenArms
open DModel (Obj raw)
open T5 (Good Setup pair high)
open Small (E)
open EChain (tag)

variable {p q : Small.Bi} {a w y z K A D : Bi} {x u : Obj}

theorem highSize (sm : K.nodes.length = 2) : (high K).nodes.length = 4 := by
  rw [high,T5.unarySize,T5.unarySize,sm]

theorem noTag (sz : (unary B w).nodes.length = 4) (sm : K.nodes.length = 2)
    (r : Row (unary B w) K x) : ¬ Enters (unary B w) (crop (unary B w) K x) := by
  intro e
  cases x with
  | bare | blue =>
    have le : (unary B w).nodes.length ≤ K.nodes.length := EChain.mono e
    omega
  | one xs =>
    rw [crop] at e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,d⟩
    · contradiction
    exact (narrow sz sm (r.2 i)).1 d

theorem noHigh (sz : z.nodes.length = 4) (sm : K.nodes.length = 2)
    (r : Row z K x) : ¬ Enters (high K) (crop z K x) := by
  intro e
  cases x with
  | bare | blue =>
    have le : (high K).nodes.length ≤ K.nodes.length := EChain.mono e
    rw [highSize sm] at le
    omega
  | one xs =>
    rw [crop] at e
    rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨i,d⟩
    · exact (narrow sz sm (r.2 (f 0))).2 (sub 0)
    exact (narrow sz sm (r.2 i)).2 (into (up _) d)

theorem disjoint (sz : (unary B w).nodes.length = 4) (sm : K.nodes.length = 2) :
    ¬ Enters (unary B w) (high K) ∧ ¬ Enters (high K) (unary B w) := by
  have no : ¬ Enters (unary B w) (high K) := by
    intro e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨_,d⟩
    · contradiction
    have le : (unary B w).nodes.length ≤ (unary C K).nodes.length := EChain.mono d
    rw [T5.unarySize] at le
    omega
  exact ⟨no,fun e => no (rev e ((highSize sm).trans sz.symm))⟩

theorem cancel (sz : D.nodes.length = 4) (e : Enters (pair D A) (pair D z)) : Enters A z := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,d⟩
  · have a := sub 1
    rcases EJPrelude.twoCases (f 1) with h|h
    · rw [h] at a
      have b := sub 0
      rcases EJPrelude.twoCases (f 0) with k|k
      · exact absurd (inj 0 1 (k.trans h.symm)) (by decide)
      rw [k] at b
      exact into a b
    rw [h] at a
    exact a
  rcases EJPrelude.twoCases i with rfl|rfl
  · have le : (pair D A).nodes.length ≤ D.nodes.length := EChain.mono d
    rw [T5Wide.pairSize sz] at le
    omega
  exact into (rootChild (a:=T5.arms D (fun _ : Fin 1 => A)) 1) d

theorem cross (sz : (unary B w).nodes.length = 4) (sm : K.nodes.length = 2)
    (r : Row (unary B w) K x) :
    ¬ Enters (pair (high K) A) (pair (unary B w) (crop (unary B w) K x)) := by
  intro cmp
  -- A whole low code cannot dive into either arm. At alignment it
  -- already needs a whole copy of the dummy in a single arm.
  rcases (constructorLaw ..).mp cmp with ⟨_,f,_,sub⟩|⟨i,d⟩
  · have e := sub 0
    rcases EJPrelude.twoCases (f 0) with h|h
    · rw [h] at e
      exact (disjoint sz sm).2 e
    rw [h] at e
    exact (noHigh sz sm r e).elim
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact (disjoint sz sm).2 (into (T5Wide.pairMark _ _) d)
  exact noHigh sz sm r (into (T5Wide.pairMark _ _) d)

open Classical in
noncomputable def body (z K : Bi) (x : Obj) :=
  if Enters z (raw x) then pair z (crop z K x) else pair (high K) (raw x)

theorem low (sz : (unary B w).nodes.length = 4) (sm : K.nodes.length = 2)
    (no : ¬ Enters (unary B w) A) : ¬ Enters (unary B w) (pair (high K) A) := by
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,d⟩
  · contradiction
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact (disjoint sz sm).1 d
  exact no d

def Ready (z K : Bi) (x : Obj) := Enters z (raw x) → Row z K x

theorem recover (sz : (unary B w).nodes.length = 4) (sm : K.nodes.length = 2)
    (edge : Enters (tag 1) (unary B w)) (hx : Ready (unary B w) K x)
    (hu : Ready (unary B w) K u) (e : Enters (body (unary B w) K x) (body (unary B w) K u)) :
    Enters (raw x) (raw u) := by
  unfold body at e
  split at e <;> rename_i a <;> split at e <;> rename_i b
  · exact SevenArms.reflect sz sm edge (hx a) (hu b) b
      (T5Wide.pairOrder sz (noTag sz sm (hu b)) e)
  · exact (low sz sm b (into (T5Wide.pairMark _ _) e)).elim
  · exact (cross sz sm (hu b) e).elim
  exact cancel (highSize sm) e

theorem separate (s : Setup p q a (unary B w) y) (sm : K.nodes.length = 2)
    (h : Ready (unary B w) K x) (m : A ∈ T5Wide.front (unary B w) y) :
    ¬ Enters A (body (unary B w) K x) := by
  unfold body
  split
  next yes => exact T5Wide.separate s m (noTag s.size sm (h yes))
  next no => exact fun e => low s.size sm no (into (T5Wide.casesFront s m).2.1 e)

theorem goodPair (ha : Good a A) (hd : Good a D) : Good a (pair A D) := by
  apply Good.node
  intro i
  rcases EJPrelude.twoCases i with rfl|rfl
  · exact ha
  exact hd

theorem goodHigh (ok : Good a K) : Good a (high K) :=
  Good.node (cs:=fun _ : Fin 1 => unary C K) (fun _ =>
    Good.node (cs:=fun _ : Fin 1 => K) (fun _ => ok))

theorem goodCrop (ok : Good a (raw x)) (small : Good a K) : Good a (crop z K x) := by
  cases x with
  | bare | blue => exact small
  | one xs =>
    apply Good.node
    intro i
    rw [swap]
    split
    · exact small
    have e := rootChild (a:=fun j => raw (xs j)) i
    exact ⟨fun f => ok.1 (into f e),fun f => ok.2.1 (into f e),fun f => ok.2.2 (into f e)⟩

theorem good (s : Setup p q a z y) (ok : Good a (raw x)) (h : Has (raw x)) (small : Good a K) :
    DGoal.Eligible p (real (body z K x)) := by
  unfold body
  split
  · exact T5Short.eligible s (into s.blue (T5Wide.pairMark _ _)) (goodPair s.tag (goodCrop ok small))
  exact T5Short.eligible s (into h (rootChild (a:=T5.arms (high K) (fun _ : Fin 1 => raw x)) 1))
    (goodPair (goodHigh small) ok)

theorem cropSize (sz : z.nodes.length = 4) (sm : K.nodes.length = 2)
    (h : Enters z (raw x)) : (crop z K x).nodes.length ≤ (raw x).nodes.length := by
  have le := EChain.mono h
  cases x with
  | bare | blue =>
    change K.nodes.length ≤ _
    omega
  | @one n xs =>
    have one (i : Fin n) :
        (swap z K (raw (xs i))).nodes.length ≤ (raw (xs i)).nodes.length := by
      rw [swap]
      split
      next e => have := EChain.mono e; omega
      exact Nat.le_refl _
    have all (l : List (Fin n)) :
        (l.map (fun i => (swap z K (raw (xs i))).nodes.length)).sum ≤
        (l.map (fun i => (raw (xs i)).nodes.length)).sum := by
      induction l with
      | nil => simp
      | cons i l ih => exact Nat.add_le_add (one i) ih
    rw [crop,raw,GoucherSize.sizeGraft,GoucherSize.sizeGraft]
    exact Nat.add_le_add_left (all (List.finRange n)) _

theorem size (sz : z.nodes.length = 4) (sm : K.nodes.length = 2) (x : Obj) :
    (body z K x).nodes.length ≤ (raw x).nodes.length + 5 := by
  unfold body
  split
  next h =>
    rw [T5Wide.pairSize sz]
    have := cropSize sz sm h
    omega
  rw [T5Wide.pairSize (highSize sm)]
  omega

#print axioms good
#print axioms size
#print axioms recover
#print axioms separate
end TreeThree.SevenCode
