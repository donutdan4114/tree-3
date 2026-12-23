import TreeThree.Greens

/-! Wrap an unmarked blue-containing tree A in G(B,A). In a comparison
to a marked code, A still needs blue. All the changed side arms of that
code are entirely green, so A compares into an unchanged arm. -/
namespace TreeThree.GreensLow
open NativeBranches FundingShapes Greens
open EJ (into Has rootChild)
open T5 (Setup Good arms frame)
open Mixed (tip)

variable {p q : Small.Bi} {a w y z A D X : Bi} {n : Nat}

theorem size (A : Bi) : (low A).nodes.length = A.nodes.length + 2 := by
  rw [low,T5.pair,frame,GoucherSize.sizeGraft]
  have h : (leaf B).nodes.length = 1 := rfl
  have eq : arms (leaf B) (fun _ : Fin 1 => A) 1 = A := rfl
  simp [List.finRange,List.ofFn_succ,h,eq]
  omega

theorem insert (A : Bi) : Enters A (low A) :=
  rootChild (a:=arms (leaf B) (fun _ : Fin 1 => A)) 1

theorem reflect (e : Enters (low A) (low D)) : Enters A D := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · obtain ⟨_,_,h⟩ := MixedOrder.cancel (z:=leaf B)
      (xs:=fun _ : Fin 1 => A) (ys:=fun _ : Fin 1 => D) ⟨f,fun {_ _} => inj _ _,sub⟩
    exact h 0
  rcases EJPrelude.twoCases i with rfl|rfl
  · have le : (low A).nodes.length ≤ 1 := EChain.mono dive
    rw [size] at le
    omega
  exact into (insert A) dive

theorem avoid (s : Setup p q a (unary B w) y) (no : ¬ Enters (unary B w) A) :
    ¬ Enters (unary B w) (low A) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
  · contradiction
  rcases EJPrelude.twoCases i with rfl|rfl
  · have h : (unary B w).nodes.length ≤ 1 := EChain.mono dive
    rw [s.size] at h
    omega
  exact no dive

theorem good (s : Setup p q a (unary B w) y) (g : Good a A) :
    DGoal.Eligible p (real (low A)) :=
  T5Short.eligible s (T5Wide.pairMark (leaf B) A) (SevenCode.goodPair (T5Short.leafGood s) g)

theorem kept (h : Has (decorate X)) : decorate X = X := by
  unfold decorate at *
  split at h
  · exact if_pos h
  next no =>
    obtain ⟨_,e⟩ := EJ.hasNode.mp h
    obtain ⟨_,f⟩ := EJ.hasNode.mp e
    exact (no f).elim

private theorem recover (m : Has A) (e : Enters (low A) (frame z (arms X (gs n)))) :
    Enters A z ∨ (Has X ∧ Enters A X) := by
  have arm {i : Fin (n+1+1)} (cmp : Enters A (arms z (arms X (gs n)) i)) :
      Enters A z ∨ (Has X ∧ Enters A X) := by
    cases i using Fin.cases with
    | zero => exact .inl cmp
    | succ j =>
      cases j using Fin.cases with
      | zero => exact .inr ⟨into m cmp,cmp⟩
      | succ i => exact (EJ.noGreen (into m cmp)).elim
  rcases (constructorLaw ..).mp e with ⟨_,_,_,sub⟩|⟨i,dive⟩
  · exact arm (sub 1)
  exact arm (into (insert A) dive)

theorem cross (_s : Setup p q a (unary B w) y) (x : Marked (unary B w))
    (m : Has A) (e : Enters (low A) (code x)) : Enters A (old x) := by
  cases x with
  | root => exact into (insert A) e
  | bare n =>
    rcases recover (z:=unary B w) (X:=tip) (n:=n) m e with ok|⟨bad,_⟩
    · exact into ok (MixedOrder.main _)
    exact (EChain.blue_not_stem _ 1 bad).elim
  | side n X g lim =>
    rcases recover (z:=unary B w) (X:=decorate X) (n:=n) m e with ok|⟨h,ent⟩
    · exact into ok (MixedOrder.main _)
    rw [kept h] at ent
    exact into ent (rootChild (a:=arms (unary B w) (arms X (bs n))) (Fin.succ 0))

theorem mark (z : Bi) (x : Marked z) : Enters z (code x) := by
  cases x with
  | root => exact EChain.self _
  | bare | side => exact MixedOrder.main _

private theorem rowGood (s : Setup p q a z y) (h : Good a X) (n : Nat) :
    Good a (frame z (arms X (gs n))) := by
  apply Good.node
  intro i
  cases i using Fin.cases with
  | zero => exact s.tag
  | succ j =>
    cases j using Fin.cases with
    | zero => exact h
    | succ _ => exact Good.tiny s (.stem 0 (by decide))

theorem eligible (s : Setup p q a (unary B w) y) (x : Marked (unary B w))
    (g : Good a (old x)) : DGoal.Eligible p (real (code x)) := by
  apply T5Short.eligible s (into s.blue (mark _ x))
  cases x with
  | root => exact s.tag
  | bare n => exact rowGood s (Good.tiny s (.stem 1 (by decide))) n
  | side n X _ _ =>
    have e : Enters X (frame (unary B w) (arms X (bs n))) :=
      rootChild (a:=arms (unary B w) (arms X (bs n))) (Fin.succ 0)
    have ok : Good a X := ⟨fun f => g.1 (into f e),fun f => g.2.1 (into f e),
      fun f => g.2.2 (into f e)⟩
    apply rowGood s (X:=decorate X)
    rw [decorate]
    split
    · exact ok
    exact SevenCode.goodHigh ok

theorem rowSize (h : z.nodes.length = 4) (X : Bi) (b : Fin 2) (n : Nat) :
    (frame z (arms X (fun _ : Fin n => leaf b))).nodes.length = 5+(X.nodes.length+n) := by
  have l : (leaf b).nodes.length = 1 := rfl
  rw [T5.frameSize h]
  simp [List.finRange,List.ofFn_succ,Function.comp_def,l,List.ofFn_const,List.sum_replicate_nat]

theorem decorSize (X : Bi) : (decorate X).nodes.length ≤ X.nodes.length+2 := by
  rw [decorate]
  split
  · omega
  rw [T5.high,T5.unarySize,T5.unarySize]

theorem fee (s : Setup p q a (unary B w) y) (x : Marked (unary B w)) :
    (code x).nodes.length ≤ (old x).nodes.length + 2 := by
  cases x with
  | root => exact Nat.le_add_right _ _
  | bare n =>
    rw [code,old]
    unfold gs bs
    rw [rowSize s.size,T5.frameSize s.size]
    have b : (leaf B).nodes.length = 1 := rfl
    have t : tip.nodes.length = 2 := rfl
    simp only [List.finRange,List.map_ofFn,Function.comp_def,List.ofFn_const,
      List.sum_replicate_nat,b,t,Nat.mul_one]
    omega
  | side n X _ _ =>
    rw [code,old]
    unfold gs bs
    rw [rowSize s.size,rowSize s.size]
    have := decorSize X
    omega

#print axioms avoid
#print axioms size
#print axioms reflect
#print axioms good
#print axioms cross
#print axioms mark
#print axioms eligible
#print axioms fee
end TreeThree.GreensLow
