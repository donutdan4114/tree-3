import TreeThree.T5

/-! Ten preliminary moves leaving every single side arm available at
turn 15. The eight fan rows all have at least two side arms. -/
namespace TreeThree.T5Wide
open NativeBranches FundingShapes TreeResearch
open T5 (Setup Good high frame arms fan sides)
open EJ (into rootChild)

abbrev Row := Nat × Nat × Nat
def rows : List Row :=
  [(0,2,0),(1,1,0),(0,1,3),(0,1,2),(0,1,1),(3,0,0),(2,0,3),(2,0,2)]

def run (z : Bi) (i : Row) := fan z i.1 i.2.1 i.2.2
def front (z y : Bi) := unary B y :: high z :: rows.map (run z)

private def check : Nat → List Row → Bool
  | _,[] => true
  | t,i::is =>
    decide (5+2*i.1+i.2.1+i.2.2 ≤ t) &&
    (is.all fun j => decide (j.1 < i.1 ∨ j.2.1 < i.2.1 ∨
      j.1+(j.2.1+j.2.2) < i.1+(i.2.1+i.2.2))) && check (t+1) is

theorem width {i : Row} (m : i ∈ rows) : 2 ≤ i.1+(i.2.1+i.2.2) :=
  of_decide_eq_true (List.all_eq_true.mp
    (by decide +kernel : rows.all (fun r => decide (2 ≤ r.1+(r.2.1+r.2.2))) = true) i m)

variable {p q : Small.Bi} {a z y X : Bi} {n t : Nat}

private theorem checked (sz : z.nodes.length = 4) {rs : List Row} (h : check t rs = true) :
    Legal Enters (fun T => T.nodes.length) t (rs.map (run z)) := by
  induction rs generalizing t with
  | nil => trivial
  | cons i is ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    refine ⟨by dsimp only [run]; rw [T5.fanSize sz]; exact h.1.1,?_,ih h.2⟩
    intro X m e
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,b,c⟩ := T5.fanOrder sz e
    rcases h.1.2 j hj with l|l|l <;> omega

private theorem noLong (s : Setup p q a z y) : ¬ Enters (unary B y) (high z) := by
  have under {T : Bi} (h : Enters (unary B y) (unary C T)) : Enters (unary B y) T := by
    rcases (constructorLaw ..).mp h with ⟨bad,_⟩|⟨_,dive⟩
    · contradiction
    exact dive
  intro cmp
  have le := EChain.mono (under (under cmp))
  rw [s.long,s.size] at le
  omega

theorem play (s : Setup p q a z y) :
    Legal Enters (fun T => T.nodes.length) 5 (front z y) := by
  refine ⟨s.long.le,?_,?_,?_,checked s.size (by decide +kernel)⟩
  · intro X m
    rcases List.mem_cons.mp m with rfl|m
    · exact noLong s
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact T5.noExtra s (T5.sideTiny i.1 i.2.1 i.2.2)
  · dsimp only
    rw [high,T5.unarySize,T5.unarySize,s.size]
  intro X m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact T5.noHigh s.size (T5.sideTiny i.1 i.2.1 i.2.2)

theorem casesFront (s : Setup p q a z y) (m : X ∈ front z y) :
    Good a X ∧ Enters z X ∧ 4 < X.nodes.length := by
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨s.extra,s.contains,by rw [s.long]; decide⟩
  rcases List.mem_cons.mp m with rfl|m
  · refine ⟨T5.Good.node (cs:=fun _ : Fin 1 => unary C z) (fun _ =>
      T5.Good.node (cs:=fun _ : Fin 1 => z) (fun _ => s.tag)),?_,?_⟩
    · exact into (rootChild (a:=fun _ : Fin 1 => z) 0)
        (rootChild (a:=fun _ : Fin 1 => unary C z) 0)
    rw [high,T5.unarySize,T5.unarySize,s.size]
    decide
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨g,e⟩ := T5.frameGood s (T5.sideTiny i.1 i.2.1 i.2.2)
  refine ⟨g,e,?_⟩
  rw [run,T5.fanSize s.size]
  omega

private theorem noArm (sz : z.nodes.length = 4) (abs : ¬ Enters z y)
    (has : Enters z X) (big : 4 < X.nodes.length) (i : Fin 2) :
    ¬ Enters X (arms z (fun _ : Fin 1 => y) i) := by
  rcases EJPrelude.twoCases i with rfl|rfl
  · intro e
    have le : X.nodes.length ≤ z.nodes.length := EChain.mono e
    omega
  exact fun e => abs (into has e)

theorem separate (s : Setup p q a z y) (m : X ∈ front z y) {H : Bi} (abs : ¬ Enters z H) :
    ¬ Enters X (T5.pair z H) := by
  obtain ⟨_,has,big⟩ := casesFront s m
  intro cmp
  rcases List.mem_cons.mp m with rfl|m
  · rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    exact noArm s.size abs has big i dive
  rcases List.mem_cons.mp m with rfl|m
  · rcases (constructorLaw ..).mp cmp with ⟨_,f,_,sub⟩|⟨i,dive⟩
    · exact noArm s.size abs (X:=unary C z) (rootChild (a:=fun _ : Fin 1 => z) 0)
        (by rw [T5.unarySize,s.size]; decide) (f 0) (sub 0)
    exact noArm s.size abs has big i dive
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
  have lt : 2 < r.1+(r.2.1+r.2.2)+1 := Nat.lt_succ_of_le (width mem)
  obtain ⟨i,dive⟩ := forcedDive _ _ _ _ lt cmp
  exact noArm s.size abs has big i dive

theorem pairSize (sz : z.nodes.length = 4) (H : Bi) :
    (T5.pair z H).nodes.length = 5 + H.nodes.length := by
  rw [T5.pair,T5.frameSize sz]
  simp [List.finRange,List.ofFn_succ]

theorem pairMark (z H : Bi) : Enters z (T5.pair z H) :=
  rootChild (a:=arms z (fun _ : Fin 1 => H)) 0

theorem pairOrder {H K : Bi} (sz : z.nodes.length = 4) (abs : ¬ Enters z K)
    (cmp : Enters (T5.pair z H) (T5.pair z K)) : Enters H K := by
  rcases (constructorLaw ..).mp cmp with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · have fix : f 0 = 0 := by
      rcases EJPrelude.twoCases (f 0) with h|h
      · exact h
      have e := sub 0
      rw [h] at e
      exact (abs e).elim
    have eq : f 1 = 1 := by
      rcases EJPrelude.twoCases (f 1) with h|h
      · exact absurd (inj 0 1 (fix.trans h.symm)) (by decide)
      exact h
    have e := sub 1
    rw [eq] at e
    exact e
  exact (noArm sz abs (pairMark z H) (by rw [pairSize sz]; omega) i dive).elim

#print axioms play
#print axioms separate
end TreeThree.T5Wide
