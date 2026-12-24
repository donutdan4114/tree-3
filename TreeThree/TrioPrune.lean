import TreeThree.ElevenPhase

/-! A triple remains a triple between any two of its comparable
representatives. Pruning down to three or two nontrivial arms
therefore gives a reserve at every intermediate allowance. -/
namespace TreeThree.TrioPrune
open TreeResearch NativeBranches FundingShapes EJ
open Small (E)
open Shift (Payload)
open Eleven (Triple)
open QuadPhase (Plain root)
open T5 (arms)
open MixedOrder (Fits frameEnter)
variable {w x y : Bi} {a : Fin 3 → Bi} {T U P : Small.Bi} {j : Nat}

def full (w : Bi) := root w (fun _ => unary C (leaf C))
def half (w : Bi) := root w (arms (leaf C) (fun _ : Fin 2 => unary C (leaf C)))

theorem fullSize (s : Payload w) : (real (full w)).n = 11 := by
  change (full w).nodes.length = _
  rw [full,QuadPhase.rootSize s]
  rfl

theorem halfSize (s : Payload w) : (real (half w)).n = 10 := by
  change (half w).nodes.length = _
  rw [half,QuadPhase.rootSize s]
  rfl

theorem fullTriple (w : Bi) : Triple w (real (full w)) :=
  QuadPhase.triple w (a:=fun _ => unary C (leaf C)) (fun _ => Eight.stem)

theorem halfTriple (w : Bi) : Triple w (real (half w)) := by
  apply QuadPhase.triple
  intro i
  cases i using Fin.cases with
  | zero => exact Eight.green
  | succ => exact Eight.stem

theorem order (s : Payload w) : ∃ p Y, Shift.Order p Y w := by
  rcases s with rfl|rfl
  · exact ⟨_,_,NineClocks.chains⟩
  exact ⟨_,_,NineClocks.stars⟩

theorem retain (s : Payload w) (bottom : Triple w P) (top : Triple w T)
    (lo : E P U) (hi : E U T) : Triple w U := by
  obtain ⟨p,Y,r⟩ := order s
  rw [←Eleven.inside r]
  have h : E (real (Eleven.blades w 3)) P := by
    obtain ⟨us,c,e⟩ := bottom
    exact ProfileTrees.law.trans ((NativeBranches.exact ..).mp
      (frameEnter (Eleven.fitsLeaves c le_rfl) _)) e.1
  exact ⟨Eleven.retainWide r (Eleven.wideTriple r top).1.1 (ProfileTrees.law.trans h lo) hi,
    Eleven.ideal w _ _ hi (Eleven.noSmall s top)⟩

theorem reserveFrom (s : Payload w) (base : Triple w P) (g : Triple w T)
    (high : E P T) (lo : P.n ≤ j) (hi : j ≤ T.n) :
    ∃ xs, TreeLegal j xs ∧ xs.length + P.n = j+1 ∧
      ∀ U ∈ xs, Triple w U ∧ E P U ∧ E U T := by
  obtain ⟨e⟩ := high
  obtain ⟨xs,ok,len,keep⟩ := MarkedPruning.reserve e j lo hi
  refine ⟨xs,ok,len,?_⟩
  intro U m
  obtain ⟨_,a,b⟩ := keep U m
  exact ⟨retain s base g a b,a,b⟩

theorem reserve (s : Payload w) (g : Triple w T) (high : E (real (full w)) T)
    (lo : 11 ≤ j) (hi : j ≤ T.n) :
    ∃ xs, TreeLegal j xs ∧ j-10 ≤ xs.length ∧
      ∀ U ∈ xs, Triple w U ∧ E (real (full w)) U ∧ E U T := by
  have sz := fullSize s
  obtain ⟨xs,ok,len,keep⟩ := reserveFrom s (fullTriple w) g high (by omega) hi
  exact ⟨xs,ok,by omega,keep⟩

theorem reserveHalf (s : Payload w) (g : Triple w T) (high : E (real (half w)) T)
    (lo : 11 ≤ j) (hi : j ≤ T.n) :
    ∃ xs, TreeLegal j xs ∧ j-10 ≤ xs.length ∧
      ∀ U ∈ xs, Triple w U ∧ E (real (half w)) U ∧ E U T := by
  have sz := halfSize s
  obtain ⟨xs,ok,len,keep⟩ := reserveFrom s (halfTriple w) g high (by omega) hi
  exact ⟨xs,ok,by omega,keep⟩

theorem edgeFit {n : Nat} {us : Fin n → Bi} (plain : ∀ i, ¬ Has (us i)) :
    Fits (fun _ : Fin n => unary C (leaf C)) us ↔ ∀ i, 2 ≤ (us i).nodes.length := by
  constructor
  · rintro ⟨f,inj,sub⟩ i
    obtain ⟨k,rfl⟩ := Finite.surjective_of_injective inj i
    exact EChain.mono (sub k)
  exact fun h => ⟨id,Function.injective_id,fun i => NineCover.greenEdge (plain i) (h i)⟩

theorem heavy (s : Payload w) (plain : Plain a) :
    E (real (full w)) (real (root w a)) ↔ ∀ i, 2 ≤ (a i).nodes.length := by
  rw [←edgeFit plain]
  exact ⟨QuadPhase.matchRoot s plain,fun h =>
    (NativeBranches.exact ..).mp (frameEnter h _)⟩

theorem heavyHalf (s : Payload w) {x y : Bi} (hx : ¬ Has x) (hy : ¬ Has y) :
    E (real (half w)) (real (root w (arms (leaf C) (EightCover.two x y)))) ↔
      2 ≤ x.nodes.length ∧ 2 ≤ y.nodes.length := by
  have clear (i) : ¬ Has (EightCover.two x y i) := by
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact hx
    exact hy
  have plain : Plain (arms (leaf C) (EightCover.two x y)) := by
    intro i
    cases i using Fin.cases with
    | zero => exact Eight.green
    | succ k => exact clear k
  constructor
  · intro e
    have h := (edgeFit clear).mp (MixedOrder.cancel (QuadPhase.matchRoot s plain e))
    exact ⟨h 0,h 1⟩
  rintro ⟨a,b⟩
  have fit := (edgeFit clear).mpr (by
    intro i
    rcases EJPrelude.twoCases i with rfl|rfl
    · exact a
    exact b)
  exact (NativeBranches.exact ..).mp (frameEnter (MixedOrder.add fit (leaf C)) _)

#print axioms reserve
#print axioms reserveHalf
#print axioms heavy
#print axioms heavyHalf
end TreeThree.TrioPrune
