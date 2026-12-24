import TreeThree.NineDefs

/-! One common test covers both a single side and two sides of which
one is a green leaf. Four green ancestors protect the ordinary single
side from the codes for multiple sides. -/
namespace TreeThree.Nine
open NativeBranches FundingShapes EJ
open Shift (Clean Payload)
open T5 (frame arms pair)
open EightFour (two pairSize)
open Mixed (low)
open Eight (permit)
open Small (E hit)
open DModel (raw view)

variable {A D M w X Y : Bi} {p q T : Small.Bi}

theorem cleanPair (a : Clean A) (d : Clean D) : Clean (pair A D) :=
  ⟨SevenCode.goodPair a.1 d.1,SevenCode.goodPair a.2 d.2⟩

theorem make (c : Clean A) (sz : A.nodes.length ≤ 4) :
    ∃ M, Marker M ∧ Enters A M := by
  by_cases b : Has A
  · exact ⟨A,⟨b,c,by omega,fun h => Eight.tooBig h sz⟩,EChain.self _⟩
  refine ⟨pair (leaf B) A,⟨T5Wide.pairMark _ _,cleanPair Eight.cleanB c,?_,?_⟩,
    rootChild (a:=arms (leaf B) (fun _ : Fin 1 => A)) 1⟩
  · rw [pairSize,show (leaf B).nodes.length = 1 from rfl]
    omega
  intro U h e
  rcases Eight.divePair e with d|d
  · exact Eight.tooBig h (X:=leaf B) (by decide) d
  exact Eight.tooBig h sz d

def shield (M X : Bi) := pair (stem C 4 M) X

theorem shieldClean (h : Marker M) (c : Clean X) : Clean (shield M X) :=
  cleanPair (ShiftGood.unitClean (ShiftGood.unitClean (ShiftGood.unitClean
    (ShiftGood.unitClean h.clean)))) c

theorem inside (M X : Bi) : Enters X (shield M X) :=
  rootChild (a:=arms (stem C 4 M) (fun _ : Fin 1 => X)) 1

theorem shieldBlue (h : Marker M) (X : Bi) : Has (shield M X) :=
  into h.blue (into (SevenArms.up _) (into (SevenArms.up _) (into (SevenArms.up _)
    (into (SevenArms.up _) (T5Wide.pairMark (stem C 4 M) X)))))

theorem shieldFee (h : Marker M) (X : Bi) :
    (shield M X).nodes.length ≤ X.nodes.length+11 := by
  rw [shield,pairSize]
  simp only [FundingShapes.stem,T5.unarySize]
  have := h.size
  omega

theorem shieldOrder (e : Enters (shield M X) (shield M Y)) : Enters X Y := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · obtain ⟨g,_,h⟩ := MixedOrder.cancel (z:=stem C 4 M)
      (xs:=fun _ : Fin 1 => X) (ys:=fun _ : Fin 1 => Y) ⟨f,fun {_ _} => inj _ _,sub⟩
    exact h 0
  rcases EJPrelude.twoCases i with rfl|rfl
  · have le : (pair (stem C 4 M) X).nodes.length ≤ (stem C 4 M).nodes.length := EChain.mono dive
    rw [pairSize] at le
    omega
  exact into (inside M X) dive

theorem lowStem (h : Marker M) (b : Has A) (k : Nat) : ¬ Enters (low A) (stem C k M) := by
  induction k with
  | zero => exact h.notLow b
  | succ k ih =>
    intro e
    obtain ⟨_,d⟩ := forcedDive _ _ _ _ (by decide : 1 < 4) e
    exact ih d

theorem lowToOne (s : Payload w) (h : Marker M) (b : Has A)
    (e : Enters (low A) (pair (unary B w) (shield M X))) :
    Enters A (pair (unary B w) X) := by
  rcases Eight.divePair e with d|d
  · exact (Eight.tooBig b s.size.le d).elim
  rcases Eight.divePair d with d|d
  · exact (lowStem h b 4 d).elim
  exact into (MixedLow.insert _) (into d (rootChild (a:=arms (unary B w) (fun _ : Fin 1 => X)) 1))

inductive Form (w M : Bi) where
  | clean (X : Bi) (b : Has X) (c : Clean X)
  | root
  | stem
  | twin
  | one (X : Bi) (c : Clean X)
  | many (m : Pack w M)

def Form.old : Form w M → Bi
  | .clean X _ _ => X
  | .root => unary B w
  | .stem => unary C (unary B w)
  | .twin => pair (unary B w) (unary B w)
  | .one X _ => pair (unary B w) X
  | .many m => m.orig

def Form.out : Form w M → Bi
  | .clean X _ _ => low X
  | .root => unary B w
  | .stem => unary C (unary B w)
  | .twin => pair (unary B w) (unary B w)
  | .one X _ => pair (unary B w) (shield M X)
  | .many m => two (unary B w) m.code

def Allowed (p q : Small.Bi) (w : Bi) := permit hit p q w .bgg
def Remain (p q : Small.Bi) (w A : Bi) (T : Small.Bi) :=
  Allowed p q w T ∧ ¬ E (real (two (unary B w) A)) T

theorem packStem (m : Pack w M) : Enters (unary C (unary B w)) m.orig := by
  have up {n : Nat} (xs : Fin n → Bi) :
      Enters (unary C (unary B w)) (frame (unary B w) xs) :=
    SevenArms.rise (xs:=arms (unary B w) xs) (i:=0) (EChain.self _)
  cases m <;> exact up _

theorem zero (X : Bi) (ys : Fin 0 → Bi) :
    arms X ys = (fun _ : Fin 1 => X) := by
  funext i
  rw [show i = 0 by omega]
  rfl

theorem unit (ys : Fin 1 → Bi) : ys = (fun _ : Fin 1 => ys 0) :=
  funext fun j => congrArg ys (Subsingleton.elim (α:=Fin 1) j 0)

theorem classify (r : Shift.Order p q w) (a : Enters A M) (h : Remain p q w A T) :
    ∃ i : Form w M, Same i.old (raw (view T)) := by
  have ok := h.1.1.1.1.1.1
  have ban {u : Bi} (e : Same u (raw (view T))) {v : Bi} (no : ¬ E (real v) T) :
      ¬ Enters v u := fun cmp =>
    no (ProfileTrees.law.trans ((NativeBranches.exact ..).mp (into cmp e.1))
      (DModel.original ok).2)
  rcases ShiftClass.classify r h.1.1 with ⟨clear,_⟩|⟨u,e⟩
  · exact ⟨.clean _ (DModel.mark ok) clear,EChain.self _,EChain.self _⟩
  have no := ban e (v:=EightCover.shape (unary B w) .bgg) h.1.2
  have miss := ban e (v:=two (unary B w) A) h.2
  cases u with
  | root => exact ⟨.root,e⟩
  | @plain n xs clear =>
    rw [Shift.shape,if_neg (by decide)] at e
    cases n with
    | zero =>
      rw [frame,zero] at e
      exact ⟨.stem,e⟩
    | succ n =>
      cases n with
      | zero =>
        rw [unit xs] at e
        exact ⟨.one _ (Eight.Multi.greenClean (clear 0)),e⟩
      | succ n => exact ⟨.many (.plain xs clear (by omega)),e⟩
  | @twin n xs clear =>
    have few := NineTime.few (hasRoot _) clear no
    rw [Shift.shape] at e
    have cases : n=0 ∨ n=1 := by omega
    rcases cases with rfl|rfl
    · rw [zero] at e
      exact ⟨.twin,e⟩
    rw [unit xs] at e
    exact ⟨.many (.twin _ (clear 0)),e⟩
  | @side n xs clear X b c =>
    have few := NineTime.few b clear no
    rw [Shift.shape] at e
    have cases : n=0 ∨ n=1 := by omega
    rcases cases with rfl|rfl
    · rw [zero] at e
      exact ⟨.one X c,e⟩
    have free : ¬ Enters M X := by
      intro sub
      apply miss
      apply MixedOrder.frameEnter
      refine ⟨id,Function.injective_id,?_⟩
      intro i
      rcases EJPrelude.twoCases i with rfl|rfl
      · exact into a sub
      exact DModel.green (clear 0)
    rw [unit xs] at e
    exact ⟨.many (.side _ _ b c free (clear 0)),e⟩

end TreeThree.Nine
