import TreeThree.ElevenBase

/-! Encode the mixed suffix into triples using a shortest arm W of the
first triple. Every encoded triple arm is G(W,X). Encoded quads contain
one double unary stem above each original first arm and have exactly
one variable slot. -/
namespace TreeThree.QuadPhase
open TreeResearch NativeBranches FundingShapes EJ
open MarkedNext (SameTree)
open T5 (frame arms pair high)
open MixedOrder (Fits frameEnter frameMatch)
open Eleven (Quad Triple Target)
open Shift (Payload)
open Small (E)

variable {w X Y Z A D : Bi} {T U V : Small.Bi} {a b c : Fin 3 → Bi}
  {t k n : Nat} {xs : List Small.Bi}

def Plain (a : Fin 3 → Bi) := ∀ i, ¬ Has (a i)
def First (a : Fin 3 → Bi) := ∀ i, (a 0).nodes.length ≤ (a i).nodes.length
def root (w : Bi) (a : Fin 3 → Bi) := frame (unary B w) a
def total (a : Fin 3 → Bi) :=
  (a 0).nodes.length + (a 1).nodes.length + (a 2).nodes.length

theorem beginAt (g : Triple w T) :
    ∃ a, Plain a ∧ First a ∧ SameTree (root w a) T := by
  obtain ⟨b,clear,eq⟩ := g
  have ex : ∃ n, ∃ i, (b i).nodes.length = n := ⟨_,0,rfl⟩
  classical
  obtain ⟨i,k⟩ := Nat.find_spec ex
  let f := Equiv.swap (0 : Fin 3) i
  refine ⟨b ∘ f,fun _ => clear _,?_,?_,?_⟩
  · intro j
    have h : f 0 = i := Equiv.swap_apply_left _ _
    simp only [Function.comp_apply,h]
    exact k.le.trans (Nat.find_min' ex ⟨f j,rfl⟩)
  · have cmp : Fits (b ∘ f) b := ⟨f,f.injective,fun _ => EChain.self _⟩
    exact ProfileTrees.law.trans ((NativeBranches.exact ..).mp (frameEnter cmp _)) eq.1
  have cmp : Fits b (b ∘ f) := ⟨f.symm,f.symm.injective,
    fun j => by simp only [Function.comp_apply,Equiv.apply_symm_apply]; exact EChain.self _⟩
  exact ProfileTrees.law.trans eq.2 ((NativeBranches.exact ..).mp (frameEnter cmp _))

theorem rootSize (s : Payload w) (a) : (root w a).nodes.length = 5 + total a := by
  rw [root,T5.frameSize s.size]
  simp only [show List.finRange 3 = [0,1,2] by decide,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,total]
  omega

theorem highSize (X) : (high X).nodes.length = X.nodes.length+2 := by
  rw [high,T5.unarySize,T5.unarySize]

theorem pairGreen (c : ¬ Has A) (d : ¬ Has D) : ¬ Has (pair A D) := by
  intro h
  obtain ⟨i,e⟩ := hasNode.mp h
  cases i using Fin.cases with
  | zero => exact c e
  | succ j => exact d e

theorem upGreen (c : ¬ Has A) : ¬ Has (unary C A) :=
  fun h => c (GreensOrder.hasUnary h)

theorem highGreen (c : ¬ Has A) : ¬ Has (high A) := upGreen (upGreen c)

theorem cancel (h : Enters (pair A X) (pair A Y)) : Enters X Y := by
  rcases (constructorLaw ..).mp h with ⟨_,f,inj,sub⟩|⟨i,d⟩
  · have fit : Fits (arms A (fun _ : Fin 1 => X)) (arms A (fun _ : Fin 1 => Y)) :=
      ⟨f,fun {_ _} => inj _ _,sub⟩
    exact (MixedOrder.cancel fit).choose_spec.2 0
  cases i using Fin.cases with
  | zero =>
    have le : (pair A X).nodes.length ≤ A.nodes.length := EChain.mono d
    rw [EightFour.pairSize] at le
    omega
  | succ j => exact into (rootChild (a:=arms A (fun _ : Fin 1 => X)) 1) d

theorem force (le : A.nodes.length ≤ X.nodes.length)
    (e : Enters (high X) (pair A Y)) : Enters X Y := by
  have hit : Enters (unary C X) A ∨ Enters (unary C X) Y := by
    rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨i,d⟩
    · have h := sub 0
      cases eq : f 0 using Fin.cases with
      | zero => rw [eq] at h; exact .inl h
      | succ j => rw [eq] at h; exact .inr h
    cases i using Fin.cases with
    | zero => exact .inl (into (SevenArms.up _) d)
    | succ j => exact .inr (into (SevenArms.up _) d)
  rcases hit with h|h
  · have := EChain.mono h
    rw [T5.unarySize] at this
    omega
  exact into (SevenArms.up _) h

theorem noHigh (A X : Bi) : ¬ Enters (pair A X) (high A) := by
  intro e
  obtain ⟨_,d⟩ := forcedDive _ _ _ _ (by decide : 1 < 2) e
  have h : (pair A X).nodes.length ≤ (unary C A).nodes.length := EChain.mono d
  have pos := List.length_pos_of_mem X.root
  rw [EightFour.pairSize,T5.unarySize] at h
  omega

def put (a b : Fin 3 → Bi) := fun i => pair (a 0) (b i)
def box (a : Fin 3 → Bi) (X : Bi) : Fin 3 → Bi :=
  arms (high (a 0)) (arms (high (a 1)) (fun _ : Fin 1 => pair (unary C (a 2)) X))

theorem putPlain (p : Plain a) (q : Plain b) : Plain (put a b) :=
  fun i => pairGreen (p 0) (q i)

theorem boxPlain (p : Plain a) (c : ¬ Has X) : Plain (box a X) := by
  intro i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · exact highGreen (p 0)
  · exact highGreen (p 1)
  exact pairGreen (upGreen (p 2)) c

theorem boxHigh (a : Fin 3 → Bi) (X i) : Enters (high (a i)) (box a X i) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · exact EChain.self _
  · exact EChain.self _
  exact EightFour.pairStem _ _

theorem putPut (h : Fits (put a b) (put a c)) : Fits b c := by
  obtain ⟨f,inj,sub⟩ := h
  exact ⟨f,inj,fun i => cancel (sub i)⟩

theorem boxBox (h : Fits (box a X) (box a Y)) : Enters X Y := by
  obtain ⟨_,_,sub⟩ := MixedOrder.cancel (MixedOrder.cancel h)
  exact cancel (sub 0)

theorem putBox (h : Fits (put a b) (box a X)) : False := by
  obtain ⟨f,inj,sub⟩ := h
  obtain ⟨i,k⟩ := (Finite.injective_iff_surjective.mp inj) 0
  have e := sub i
  rw [k] at e
  exact noHigh _ _ e

theorem toPut (p : First a) (hi : ∀ i, Enters (high (a i)) (c i))
    (h : Fits c (put a b)) : Fits a b := by
  obtain ⟨f,inj,sub⟩ := h
  exact ⟨f,inj,fun i => force (p i) (into (hi i) (sub i))⟩

theorem putSize (p : First a) (b : Fin 3 → Bi) :
    total (put a b) ≤ total b + total a + 3 := by
  have := p 1
  have := p 2
  simp only [total,put,EightFour.pairSize]
  omega

theorem boxSize (a : Fin 3 → Bi) (X : Bi) :
    total (box a X) = X.nodes.length + total a + 6 := by
  change (high (a 0)).nodes.length + (high (a 1)).nodes.length +
    (pair (unary C (a 2)) X).nodes.length = _
  rw [highSize,highSize,EightFour.pairSize,T5.unarySize,total]
  omega

end TreeThree.QuadPhase
