import TreeThree.NineForms
import TreeThree.NineCoverDefs

/-! A replay after the four green leaves. A second copy of the tag
can have at most one green companion. Replace this side forest by
four green arms, three of which are leaves. -/
namespace TreeThree.NineQuad
open NativeBranches FundingShapes EJ
open T5 (frame arms pair)
open MixedOrder (Fits frameEnter frameMatch main)
open Greens (gs)
open Shift (Payload Clean)
open DModel (raw view)
open Nine (Allowed)
open Small (E)

variable {w X Y z : Bi} {n m : Nat} {xs : Fin n → Bi} {ys : Fin m → Bi}
variable {p q T : Small.Bi}

inductive Form (w : Bi) where
  | low (A : Bi) (b : Has A) (c : Clean A)
  | root
  | short {n : Nat} (xs : Fin n → Bi) (c : ∀ i, ¬ Has (xs i)) (le : n ≤ 2)
  | long (xs : Fin 3 → Bi) (c : ∀ i, ¬ Has (xs i))
  | side {n : Nat} (xs : Fin n → Bi) (c : ∀ i, ¬ Has (xs i)) (le : n ≤ 1)
      (X : Bi) (b : Has X) (ok : Clean X)
  | twin {n : Nat} (xs : Fin n → Bi) (c : ∀ i, ¬ Has (xs i)) (le : n ≤ 1)

def Form.old : Form w → Bi
  | .low A _ _ => A
  | .root => unary B w
  | .short xs _ _ => frame (unary B w) xs
  | .long xs _ => frame (unary B w) xs
  | .side xs _ _ X _ _ => frame (unary B w) (arms X xs)
  | .twin xs _ _ => frame (unary B w) (arms (unary B w) xs)

def Remain (p q : Small.Bi) (w : Bi) (u : NineCover.Candidate) (T : Small.Bi) :=
  Allowed p q w T ∧ ¬ E (real (NineCover.shape (unary B w) u)) T

theorem classify (r : Shift.Order p q w) (h : Remain p q w .gggg T) :
    ∃ i : Form w, Same i.old (raw (view T)) := by
  have ok := h.1.1.1.1.1.1
  have ban {u : Bi} (e : Same u (raw (view T))) {v : Bi} (no : ¬ E (real v) T) :
      ¬ Enters v u := fun cmp =>
    no (ProfileTrees.law.trans ((NativeBranches.exact ..).mp (into cmp e.1))
      (DModel.original ok).2)
  rcases ShiftClass.classify r h.1.1 with ⟨clear,_⟩|⟨u,e⟩
  · exact ⟨.low _ (DModel.mark ok) clear,EChain.self _,EChain.self _⟩
  have no := ban e (v:=EightCover.shape (unary B w) .bgg) h.1.2
  cases u with
  | root => exact ⟨.root,e⟩
  | @plain n xs clear =>
    by_cases le : n ≤ 2
    · exact ⟨.short xs clear le,e⟩
    have eq : n = 3 := by
      by_contra ne
      apply ban e h.2
      have fit : 4 ≤ n := by omega
      exact frameEnter (xs:=gs 4) (ys:=xs) ⟨Fin.castLE fit,
        fun _ _ a => Fin.ext (congrArg (Fin.val (n:=n)) a),fun _ => DModel.green (clear _)⟩ _
    subst n
    exact ⟨.long xs clear,e⟩
  | twin xs clear => exact ⟨.twin xs clear (NineTime.few (hasRoot _) clear no),e⟩
  | side xs clear X b c => exact ⟨.side xs clear (NineTime.few b clear no) X b c,e⟩

def lift (xs : Fin n → Bi) (i : Fin n) := unary C (xs i)
def quad (xs : Fin n → Bi) := arms (graft C xs) (gs 3)

theorem quadPure (c : ∀ i, ¬ Has (xs i)) (i) : ¬ Has (quad xs i) := by
  cases i using Fin.cases with
  | zero =>
    intro e
    obtain ⟨k,d⟩ := hasNode.mp e
    exact c k d
  | succ j => exact Eight.green

theorem liftPure (c : ∀ i, ¬ Has (xs i)) (i) : ¬ Has (lift xs i) :=
  fun e => c i (GreensOrder.hasUnary e)

theorem liftSize (s : Payload w) (xs : Fin n → Bi) (le : n ≤ 2) :
    (frame (unary B w) (lift xs)).nodes.length ≤ (frame (unary B w) xs).nodes.length + 2 := by
  rw [T5.frameSize s.size,T5.frameSize s.size]
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl|rfl|rfl <;>
    simp only [List.finRange,List.map_ofFn,List.ofFn_succ,List.ofFn_zero,Function.comp_def,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,lift,T5.unarySize] <;> omega

theorem quadSize (s : Payload w) (xs : Fin n → Bi) :
    (frame (unary B w) (quad xs)).nodes.length =
      (frame (unary B w) (arms (unary B w) xs)).nodes.length := by
  rw [quad,EightChain.costArm s,EightChain.costArm s,EightChain.plainSize s,s.size,
    T5.frameSize s.size,GoucherSize.sizeGraft]
  omega

theorem compress (h : Fits (lift xs) (lift ys)) : Fits xs ys := by
  obtain ⟨f,inj,sub⟩ := h
  exact ⟨f,inj,fun i => GreensOrder.cancelUnary (sub i)⟩

theorem enterQuad (h : Fits (lift xs) (quad ys)) : Fits xs ys := by
  obtain ⟨f,inj,sub⟩ := h
  have fixed (i) : f i = 0 := by
    cases eq : f i using Fin.cases with
    | zero => rfl
    | succ j =>
      have d := sub i
      rw [eq] at d
      have tiny : (unary C (xs i)).nodes.length ≤ 1 := EChain.mono d
      rw [T5.unarySize] at tiny
      have := List.length_pos_of_mem (xs i).root
      omega
  have mapped (i) : ∃ j, Enters (xs i) (ys j) := by
    have d := sub i
    rw [fixed i] at d
    have e : Enters (unary C (xs i)) (graft C ys) := d
    rcases (constructorLaw ..).mp e with ⟨_,g,_,k⟩|⟨j,k⟩
    · exact ⟨g 0,k 0⟩
    exact ⟨j,into (SevenArms.up _) k⟩
  exact ⟨fun i => (mapped i).choose,fun i j _ => inj ((fixed i).trans (fixed j).symm),
    fun i => (mapped i).choose_spec⟩

theorem quadOrder (h : Fits (quad xs) (quad ys)) (le : n ≤ 1) : Fits xs ys := by
  obtain ⟨f,_,sub⟩ := h
  have one : Enters (graft C xs) (graft C ys) := by
    have d := sub 0
    cases eq : f 0 using Fin.cases with
    | zero => rw [eq] at d; exact d
    | succ i =>
      rw [eq] at d
      have g : Enters (leaf C) (graft C ys) :=
        (constructorLaw ..).mpr (.inl ⟨rfl,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩)
      exact into d g
  rcases (constructorLaw ..).mp one with ⟨_,g,inj,k⟩|⟨j,k⟩
  · exact ⟨g,fun _ _ e => inj _ _ e,k⟩
  exact ⟨fun _ => j,fun i i' _ => Fin.ext (by omega),
    fun i => into (rootChild (a:=xs) i) k⟩

end TreeThree.NineQuad
