import TreeThree.T5ShortCore

/-! A five-move prefix below either fourth pattern. Its last three
members have side forests [0,0], [10], [01]. -/
namespace TreeThree.T5Short
open NativeBranches FundingShapes
open EJ (Has into hasRoot hasNode rootChild noGreen)
open DModel (Obj)
open T5 (Setup Good pair frame arms fan high)
open EJPrelude (M twoCases)
open TreeResearch

def twig := unary C (leaf B)
def triple (z : Bi) := fan z 0 2 0
def front (z y : Bi) := [unary B y,high z,triple z,pair z twig,pair z (M 0)]

variable {p q : Small.Bi} {a w y z X : Bi} {x : Obj} {n : Nat} {xs : Fin n → Bi}

theorem frontSize (s : Setup p q a z y) :
    (high z).nodes.length = 6 ∧ (triple z).nodes.length = 7 ∧
    (pair z twig).nodes.length = 7 ∧ (pair z (M 0)).nodes.length = 7 := by
  refine ⟨by rw [high,T5.unarySize,T5.unarySize,s.size],
    by rw [triple,T5.fanSize s.size],?_,?_⟩ <;>
    rw [pair,T5.frameSize s.size] <;> rfl

private theorem longHigh (s : Setup p q a z y) : ¬ Enters (unary B y) (high z) := by
  have under {T : Bi} (h : Enters (unary B y) (unary C T)) : Enters (unary B y) T := by
    rcases (constructorLaw ..).mp h with ⟨bad,_⟩|⟨_,dive⟩
    · contradiction
    exact dive
  intro cmp
  have le := EChain.mono (under (under cmp))
  rw [s.long,s.size] at le
  omega

private theorem highUse (z : Bi) : Enters z (high z) :=
  into (rootChild (a:=fun _ : Fin 1 => z) 0)
    (rootChild (a:=fun _ : Fin 1 => unary C z) 0)

private theorem frameUse (z : Bi) (xs : Fin n → Bi) :
    Enters z (frame z xs) := rootChild (a:=arms z xs) 0

private theorem frameCap (s : Setup p q a z y) {xs : Fin n → Bi}
    (small : ∀ i, (xs i).nodes.length ≤ 3) (i : Fin (n+1)) :
    (arms z xs i).nodes.length ≤ 4 := by
  cases i using Fin.cases with
  | zero => exact s.size.le
  | succ j => exact Nat.le.step (small j)

private theorem noAbove (s : Setup p q a z y) (small : ∀ i, (xs i).nodes.length ≤ 3) :
    ¬ Enters (unary B y) (frame z xs) ∧ ¬ Enters (high z) (frame z xs) := by
  have no {U : Bi} {i} (big : 4 < U.nodes.length) (e : Enters U (arms z xs i)) :=
    Nat.not_le_of_lt big ((EChain.mono e).trans (frameCap s small _))
  constructor
  · intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨_,dive⟩
    · contradiction
    exact no (U:=unary B y) (by rw [s.long]; decide) dive
  intro cmp
  rcases (constructorLaw ..).mp cmp with ⟨_,_,_,sub⟩|⟨_,dive⟩
  · exact no (U:=unary C z) (by rw [T5.unarySize,s.size]; decide) (sub 0)
  exact no (U:=high z) (by rw [(frontSize s).1]; decide) dive

private theorem noTriple (s : Setup p q a z y) (small : X.nodes.length ≤ 3) :
    ¬ Enters (triple z) (pair z X) := by
  intro cmp
  obtain ⟨i,dive⟩ := forcedDive _ _ _ _ (by decide : 2<3) cmp
  have le : (triple z).nodes.length ≤ 4 :=
    (EChain.mono dive).trans (frameCap s (xs:=fun _ : Fin 1 => X) (fun _ => small) i)
  rw [(frontSize s).2.1] at le
  omega

private theorem noPair (s : Setup p q a z y) :
    ¬ Enters (pair z twig) (pair z (M 0)) := by
  intro cmp
  obtain ⟨_,_,sub⟩ := T5.frameMatch s.size (fun _ => .marked) cmp
  have e : Enters twig (M 0) := sub 0
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨_,dive⟩
  · contradiction
  exact noGreen (into (hasNode.mpr ⟨0,hasRoot _⟩ : Has twig) dive)

private theorem avoidAll (s : Setup p q a z y) (U : Bi)
    (m : U ∈ [triple z,pair z twig,pair z (M 0)]) :
    ¬ Enters (unary B y) U ∧ ¬ Enters (high z) U := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact noAbove s (fun i => (T5.sideTiny 0 2 0 i).size)
  · exact noAbove s (xs:=fun _ : Fin 1 => twig) (fun _ => by dsimp only; decide)
  exact noAbove s (xs:=fun _ : Fin 1 => M 0) (fun _ => by dsimp only; decide)

theorem play (s : Setup p q a z y) :
    Legal Enters (fun T => T.nodes.length) 5 (front z y) := by
  obtain ⟨u,v,r,t⟩ := frontSize s
  refine ⟨s.long.le,?_,u.le,fun U m => (avoidAll s U m).2,v.le,?_,by dsimp only; omega,?_,
    by dsimp only; omega,by simp,trivial⟩
  · intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact longHigh s
    exact (avoidAll s _ m).1
  · intro U m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact noTriple s (by decide)
  intro U m
  rw [List.mem_singleton.mp m]
  exact noPair s

theorem frontGood (s : Setup p q a z y) (U : Bi) (m : U ∈ front z y) :
    Good a U ∧ Enters z U := by
  simp only [front,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact ⟨s.extra,s.contains⟩
  · exact ⟨T5.Good.node (cs:=fun _ : Fin 1 => unary C z) (fun _ =>
      T5.Good.node (cs:=fun _ : Fin 1 => z) (fun _ => s.tag)),highUse z⟩
  · exact T5.frameGood s (T5.sideTiny 0 2 0)
  · refine ⟨T5.Good.node (cs:=arms z (fun _ : Fin 1 => twig)) ?_,frameUse _ _⟩
    intro i
    rcases twoCases i with rfl|rfl
    · exact s.tag
    exact T5.Good.node (cs:=fun _ : Fin 1 => leaf B) (fun _ => leafGood s)
  exact T5.frameGood s (xs:=fun _ : Fin 1 => M 0) (fun _ => .marked)

private theorem blocked (s : Setup p q a (unary B w) y) (h : Inputs a (unary B w) x)
    (has : Enters (unary B w) X) (big : 4 < X.nodes.length) (i : Fin 2) :
    ¬ Enters X (if i.val=0 then DShort.data x else token (unary B w) x) := by
  intro cmp
  split at cmp
  · exact noLong s h (into has cmp)
  have few : (token (unary B w) x).nodes.length ≤ 4 := by
    cases x with
    | blue | bare => exact s.size.le
    | one => exact (by decide : 1≤4)
  exact Nat.not_le_of_lt big ((EChain.mono cmp).trans few)

private theorem noSide (s : Setup p q a (unary B w) y) (h : Inputs a (unary B w) x)
    (has : Has X) (big : 1 < X.nodes.length) :
    ¬ Enters (pair (unary B w) X) (body (unary B w) x) := by
  intro cmp
  let z := unary B w
  have present : Enters z (pair z X) := frameUse _ _
  have r := keep s h (into present cmp)
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · have nonzero : f 0 ≠ 0 := by
      intro eq
      have e := sub 0
      rw [eq] at e
      exact noLong s h e
    have eq : f 1 = 0 := by
      rcases twoCases (f 1) with a|a
      · exact a
      exact absurd (inj 0 1 (((twoCases (f 0)).resolve_left nonzero).trans a.symm)) (by decide)
    have e := sub 1
    rw [eq] at e
    change Enters X (DShort.data x) at e
    cases x with
    | bare => exact Nat.not_le_of_lt big (EChain.mono e)
    | blue T clear => exact clear (into has e)
    | one => simp [DShort.rank] at r
  have large : 4 < (pair (unary B w) X).nodes.length := by
    rw [pair,T5.frameSize s.size]
    omega
  exact blocked s h present large i dive

theorem separate (s : Setup p q a (unary B w) y) (h : Inputs a (unary B w) x)
    (U : Bi) (m : U ∈ front (unary B w) y) :
    ¬ Enters U (body (unary B w) x) := by
  have intoU := (frontGood s _ m).2
  have sizes := frontSize s
  simp only [front,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    exact blocked s h intoU (by rw [s.long]; decide) i dive
  · intro cmp
    rcases (constructorLaw ..).mp cmp with ⟨_,f,_,sub⟩|⟨i,dive⟩
    · exact blocked s h (X:=unary C (unary B w))
        (rootChild (a:=fun _ : Fin 1 => unary B w) 0)
        (by rw [T5.unarySize,s.size]; decide) (f 0) (sub 0)
    exact blocked s h intoU (by rw [sizes.1]; decide) i dive
  · intro cmp
    obtain ⟨i,dive⟩ := forcedDive _ _ _ _ (by decide : 2 < 3) cmp
    exact blocked s h intoU (by rw [sizes.2.1]; decide) i dive
  · exact noSide s h (hasNode.mpr ⟨0,hasRoot _⟩) (by decide)
  exact noSide s h (hasRoot _) (by decide)

#print axioms play
#print axioms separate
end TreeThree.T5Short
