import TreeThree.Greens
import TreeThree.T5WideFront

/-! Five initial moves leave one arbitrary side arm and any number
of single green leaves available. The side arm can be a second tag. -/
namespace TreeThree.GreensFront
open NativeBranches FundingShapes TreeResearch
open T5 (Setup Good high frame arms fan sides)
open EJ (Has into rootChild)
open Greens (gs Marked decorate code)

variable {p q : Small.Bi} {a z y X U V : Bi} {n k b : Nat}

def rows (z : Bi) := [fan z 0 2 0,fan z 1 1 0,fan z 2 0 0]
def front (z y : Bi) := unary B y :: high z :: rows z

theorem length (z y : Bi) : (front z y).length = 5 := rfl

private theorem shape (m : X ∈ rows z) :
    ∃ k b, X = fan z k b 0 ∧ k+b = 2 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> exact ⟨_,_,rfl,rfl⟩

private theorem avoid (s : Setup p q a z y) (m : X ∈ rows z) :
    ¬ Enters (unary B y) X ∧ ¬ Enters (high z) X := by
  obtain ⟨k,b,rfl,_⟩ := shape m
  exact ⟨T5.noExtra s (T5.sideTiny k b 0),T5.noHigh s.size (T5.sideTiny k b 0)⟩

theorem play (s : Setup p q a z y) :
    Legal Enters (fun t => t.nodes.length) 5 (front z y) := by
  refine ⟨s.long.le,?_,?_,fun _ m => (avoid s m).2,?_,?_,?_,?_,?_,by simp,trivial⟩
  · intro X m
    rcases List.mem_cons.mp m with rfl|m
    · exact (T5Wide.play s).2.1 _ (.head _)
    exact (avoid s m).1
  · dsimp only
    rw [high,T5.unarySize,T5.unarySize,s.size]
  · dsimp only; rw [T5.fanSize s.size]
  · intro X m cmp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> have := (T5.fanOrder s.size cmp).2.1 <;> omega
  · dsimp only; rw [T5.fanSize s.size]
  · intro X m cmp
    obtain rfl := List.mem_singleton.mp m
    have := (T5.fanOrder s.size cmp).2.1
    omega
  dsimp only; rw [T5.fanSize s.size]

theorem casesFront (s : Setup p q a z y) (m : X ∈ front z y) :
    Good a X ∧ Enters z X := by
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨s.extra,s.contains⟩
  rcases List.mem_cons.mp m with rfl|m
  · obtain ⟨g,h,_⟩ := T5Wide.casesFront s (X:=high z) (.tail _ (.head _))
    exact ⟨g,h⟩
  obtain ⟨k,b,rfl,_⟩ := shape m
  exact T5.frameGood s (T5.sideTiny k b 0)

theorem big (s : Setup p q a z y) (m : X ∈ front z y) : 4 < X.nodes.length := by
  rcases List.mem_cons.mp m with rfl|m
  · rw [s.long]; decide
  rcases List.mem_cons.mp m with rfl|m
  · rw [high,T5.unarySize,T5.unarySize,s.size]; decide
  obtain ⟨k,b,rfl,_⟩ := shape m
  rw [T5.fanSize s.size]
  omega

/-- If the decorated arm contains the tag, the two embed into each other. -/
theorem limit (h : Has z) (lim : Enters z U → Enters U z) :
    Enters z (decorate U) → Enters (decorate U) z := by
  unfold decorate
  split
  · exact lim
  rename_i no
  intro e
  have m : Has (high U) := into h e
  obtain ⟨_,m⟩ := EJ.hasNode.mp m
  obtain ⟨_,m⟩ := EJ.hasNode.mp m
  exact (no m).elim

private theorem noDive (s : Setup p q a z y) (lim : Enters z U → Enters U z)
    (mark : Enters z X) (large : 4 < X.nodes.length)
    (i : Fin (n+1+1)) : ¬ Enters X (arms z (arms U (gs n)) i) := by
  intro cmp
  have no : ¬ Enters X z := fun e => Nat.not_le_of_lt large ((EChain.mono e).trans s.size.le)
  cases i using Fin.cases with
  | zero => exact no cmp
  | succ i =>
    cases i using Fin.cases with
    | zero => exact no (into cmp (lim (into mark cmp)))
    | succ j => exact EJ.noGreen (into s.blue (into mark cmp))

private theorem heavy (i : Fin (k+(b+0))) : ¬ Enters (sides k b 0 i) (leaf C) := by
  cases i using Fin.addCases with
  | left i =>
    rw [sides,EJ.join_left]
    exact fun e => (by decide : ¬ 2 ≤ 1) (EChain.mono e)
  | right i =>
    rw [sides,EJ.join_right]
    cases i using Fin.addCases with
    | left j => rw [EJ.join_left]; exact EJ.noGreen
    | right j => exact j.elim0

/-- Every side arm of a fan is either blue or has two vertices.
Only the first side arm of a code can receive such an arm. -/
private theorem noFit (two : k+b=2) :
    ¬ MixedOrder.Fits (sides k b 0) (arms U (gs n)) := by
  rintro ⟨f,inj,sub⟩
  have fixed (i : Fin (k+(b+0))) : f i = 0 := by
    have e := sub i
    cases h : f i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [h] at e
      exact (heavy i e).elim
  let i : Fin (k+(b+0)) := ⟨0,by omega⟩
  let j : Fin (k+(b+0)) := ⟨1,by omega⟩
  have bad : (0 : Nat) = 1 := congrArg Fin.val (inj ((fixed i).trans (fixed j).symm))
  contradiction

theorem separateFrame (s : Setup p q a z y) (m : X ∈ front z y)
    (lim : Enters z U → Enters U z) (n : Nat) :
    ¬ Enters X (frame z (arms U (gs n))) := by
  have no := noDive (n:=n) s lim (casesFront s m).2 (big s m)
  intro cmp
  rcases List.mem_cons.mp m with rfl|m
  · rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    exact no i dive
  rcases List.mem_cons.mp m with rfl|m
  · rcases (constructorLaw ..).mp cmp with ⟨_,f,_,sub⟩|⟨i,dive⟩
    · have tag : Enters z (unary C z) := rootChild (a:=fun _ : Fin 1 => z) 0
      exact noDive s lim tag (by rw [T5.unarySize,s.size]; decide) (f 0) (sub 0)
    exact no i dive
  obtain ⟨k,b,rfl,two⟩ := shape m
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · apply noFit (U:=U) (n:=n) two
    exact MixedOrder.cancel (z:=z) ⟨f,fun {_ _} => inj _ _,sub⟩
  exact no i dive

theorem separate (s : Setup p q a z y) (m : X ∈ front z y) (u : Marked z) :
    ¬ Enters X (code u) := by
  cases u with
  | root =>
    intro e
    have le : X.nodes.length ≤ z.nodes.length := EChain.mono e
    exact Nat.not_le_of_lt (big s m) (le.trans s.size.le)
  | bare n =>
    refine separateFrame (U:=Mixed.tip) s m ?_ n
    intro e
    have le : z.nodes.length ≤ 2 := EChain.mono e
    rw [s.size] at le
    omega
  | side n U _ lim => exact separateFrame s m (limit s.blue lim) n

#print axioms play
#print axioms casesFront
#print axioms separate
end TreeThree.GreensFront
