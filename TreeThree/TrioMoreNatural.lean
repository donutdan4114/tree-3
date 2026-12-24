import TreeThree.TrioMoreFinal

/-! The two new unknowns as ordinary unordered triple games.
A fixed singleton still consumes one vertex in the pair game. -/
namespace TreeThree.TrioMore
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open T5 (frame arms high)
open EightCover (two)
open MixedOrder (Fits frameEnter)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total matchRoot upGreen highGreen highSize)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open Phase (Best)
open Trio

variable {w A D X Y Z : Bi} {T U V : Small.Bi} {a b : Fin 3 → Bi}
  {t k j n : Nat} {xs : List Small.Bi}


def Three (x : QuadPhase.Trio) := ∀ i, 3 ≤ (x i).n
def Pair (x : QuadPhase.Trio) := ∃ i, (x i).n = 1 ∧ ∀ j, j ≠ i → 3 ≤ (x j).n

theorem tripleCriterion (s : Payload w) (p : Plain a) (e : SameTree (root w a) T) :
    LargeTriple w T ↔ ∀ i, 3 ≤ (a i).nodes.length := by
  rw [largeTripleIff s]
  constructor
  · rintro ⟨b,c,g,d⟩ i
    obtain ⟨f,inj,sub⟩ := matchRoot s p (ProfileTrees.law.trans d.1 e.2)
    obtain ⟨k,rfl⟩ := Finite.surjective_of_injective inj i
    exact (g k).trans (EChain.mono (sub _))
  exact fun g => ⟨a,p,g,e⟩

theorem raiseTwo (f : Fits a b) (g : ∃ i, ∀ j, j ≠ i → 3 ≤ (a j).nodes.length) :
    ∃ i, ∀ j, j ≠ i → 3 ≤ (b j).nodes.length := by
  obtain ⟨i,m⟩ := g
  obtain ⟨u,inj,sub⟩ := f
  refine ⟨u i,?_⟩
  intro j ne
  obtain ⟨k,rfl⟩ := Finite.surjective_of_injective inj j
  exact (m k (fun h => ne (congrArg u h))).trans (EChain.mono (sub _))

theorem pairCriterion (s : Payload w) (p : Plain a) (e : SameTree (root w a) T) :
    LargePair w T ↔ ∃ i, (a i).nodes.length = 1 ∧ ∀ j, j ≠ i → 3 ≤ (a j).nodes.length := by
  constructor
  · intro h
    obtain ⟨i,n,_⟩ := (middleCriterion s p e).mp h.1
    obtain ⟨A,D,c,d,l,m,q⟩ := largeArms s h
    have big : ∃ i, ∀ j, j ≠ i → 3 ≤ (low A D j).nodes.length := by
      refine ⟨0,?_⟩
      intro j ne
      rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
      · contradiction
      · exact l
      exact m
    obtain ⟨k,g⟩ := raiseTwo (matchRoot s p (ProfileTrees.law.trans q.1 e.2)) big
    have eq : i = k := by
      by_contra ne
      have := g i ne
      omega
    exact ⟨i,n,eq.symm ▸ g⟩
  rintro ⟨i,n,g⟩
  have h := (middleCriterion s p e).mpr ⟨i,n,fun j ne => Nat.le_trans (by decide) (g j ne)⟩
  obtain ⟨A,D,c,d,l,m,q⟩ := pairForm s h
  obtain ⟨k,f⟩ := raiseTwo (matchRoot s (lowPlain c d) (ProfileTrees.law.trans e.1 q.2)) ⟨i,g⟩
  have eq : (0 : Fin 3) = k := by
    by_contra ne
    have : 3 ≤ 1 := f 0 ne
    contradiction
  subst k
  exact (largePairIff s).mpr ⟨A,D,c,d,f 1 (by decide),f 2 (by decide),q⟩

-- Same transport argument as the private lemma in TrioNatural.
private theorem transport (s : Payload w) (t : Nat) {A : Small.Bi → Prop}
    (H : (Fin 3 → Nat) → Prop)
    (all : ∀ T, A T → Triple w T)
    (rule : ∀ {a T}, Plain a → SameTree (root w a) T → (A T ↔ H (fun i => (a i).nodes.length))) :
    Maximum (fun x => H (fun i => (x i).n)) t (peak (t+5) A) := by
  constructor
  · obtain ⟨xs,ok,permit,len⟩ := (peakSpec (t+5) A).1
    obtain ⟨ys,leg,k,each⟩ := QuadPhase.unpackTriple s ok (fun U m => all U (permit U m))
    refine ⟨ys,leg,?_,k.trans len⟩
    intro x m
    obtain ⟨U,b,a,rfl,p,e⟩ := each x m
    exact (rule p e).mp (permit U b)
  intro ys ok permit
  obtain ⟨leg,_⟩ := QuadPhase.packTriple s ok
  have cap := (peakSpec (t+5) A).2 _ leg (by
    intro T m
    obtain ⟨x,b,rfl⟩ := List.mem_map.mp m
    have id := (NativeBranches.exact ..).mp (EChain.self (root w (QuadPhase.place x)))
    apply (rule (QuadPhase.placePlain x) ⟨id,id⟩).mpr
    simp only [QuadPhase.place,NativeAddresses.size]
    exact permit x b)
  rwa [List.length_map] at cap

theorem tripleSpec (t : Nat) : Maximum Three t (triple t) :=
  transport plain t (A:=LargeTriple (DPrelude.green 2))
    (fun r => ∀ i, 3 ≤ r i) (fun _ h => h.1.1) (tripleCriterion plain)

theorem pairSpec (t : Nat) : Maximum Pair t (pair t) :=
  transport plain t (A:=LargePair (DPrelude.green 2))
    (fun r => ∃ i, r i = 1 ∧ ∀ j, j ≠ i → 3 ≤ r j)
    (fun _ h => by
      have g := h.1
      rw [Both,←pairIff plain] at g
      exact g.1.1) (pairCriterion plain)

open GoucherRuns (weak)

noncomputable def twoBands (t : Nat) := pair t + rowLength t
noncomputable def threeBands (t : Nat) := triple t + twoBands (afterTriple t)

theorem twoEq (h : 26 ≤ t) : middle t = twoBands t := by
  have pos := lastLength plain (t:=t + pair t + 5) (by omega)
  rw [show t + pair t + 5 - 9 = t + pair t - 4 by omega] at pos
  have := middleLength h
  unfold twoBands rowLength
  omega

theorem threeEq (h : 27 ≤ t) : thick t = threeBands t := by
  rw [thickLength (by omega),twoEq (by omega)]
  rfl

/-- Exact reduction for the unframed triple game to the two stricter
maxima and weak. This leaves all three of these functions to evaluate. -/
theorem length (h : 27 ≤ t) :
    QuadPhase.triples t = threeBands t + twoBands (t + threeBands t) +
      weak (t + threeBands t + twoBands (t + threeBands t) - 3) := by
  rw [Trio.length (by omega),Trio.next,threeEq h,twoEq (by omega)]

#print axioms twoEq
#print axioms threeEq
#print axioms length
#print axioms tripleSpec
#print axioms pairSpec
end TreeThree.TrioMore
