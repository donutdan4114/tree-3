import TreeThree.T5Rows

/-! Turns five through nine force a shorter payload, fewer ancestors
and then smaller side trees, all independently of the tag shape. -/
namespace TreeThree.T5
open NativeBranches FundingShapes TreeResearch
open EJPrelude (M)
open DPrelude (Tiny green Run)

def pair (z X : Bi) := frame z (fun _ : Fin 1 => X)
variable {p q : Small.Bi} {a z y X Y T : Bi} {t n b c k : Nat} {P : Bi → Prop}

private theorem pairSize (sz : z.nodes.length = 4) (X : Bi) :
    (pair z X).nodes.length = 5 + X.nodes.length := by
  rw [pair,frameSize sz]
  simp [List.finRange,List.ofFn_succ]

private theorem pairOrder (sz : z.nodes.length = 4) (ok : Tiny Y)
    (cmp : Enters (pair z X) (pair z Y)) : Enters X Y := by
  obtain ⟨_,_,sub⟩ := frameMatch sz (fun _ => ok) cmp
  exact sub 0

private theorem avoidMark (sz : z.nodes.length = 4) :
    ¬ Enters (pair z (M 0)) (fan z k b c) := by
  intro cmp
  obtain ⟨f,_,sub⟩ := frameMatch sz (sideTiny k b c) cmp
  have h : Enters (M 0) (sides k b c (f 0)) := sub 0
  rcases sideCases (f 0) with e|e|e <;> rw [e] at h
  · exact EChain.blue_not_stem _ 1 h
  · exact (by decide : ¬2 ≤ 1) (EChain.mono h)
  exact EChain.blue_not_stem _ 0 h

private theorem avoidChain (sz : z.nodes.length = 4) :
    ¬ Enters (pair z (green 2)) (fan z k b c) := by
  intro cmp
  obtain ⟨f,_,sub⟩ := frameMatch sz (sideTiny k b c) cmp
  have h : Enters (green 2) (sides k b c (f 0)) := sub 0
  rcases sideCases (f 0) with e|e|e <;> rw [e] at h
  · exact (by decide : ¬3 ≤ 2) (EChain.mono h)
  · exact (by decide : ¬3 ≤ 1) (EChain.mono h)
  exact (by decide : ¬3 ≤ 1) (EChain.mono h)

private theorem add (X : Bi) (fit : X.nodes.length ≤ t) (rest : Run (t+1) n P)
    (sep : ∀ T, P T → ¬Enters X T) :
    Run t (n+1) (fun T => T=X ∨ P T) := by
  obtain ⟨xs,ok,len,form⟩ := rest
  refine ⟨X::xs,⟨fit,fun T h => sep T (form T h),ok⟩,by rw [List.length_cons,len],?_⟩
  exact fun T h => Or.imp_right (form T) (List.mem_cons.mp h)

private def Body (z T : Bi) :=
  T=pair z (M 0) ∨ T=pair z (green 2) ∨ T=fan z 2 0 0 ∨ Last z T

private theorem body (sz : z.nodes.length = 4) : Run 7 8589934587 (Body z) := by
  have ninth := add (t:=9) (fan z 2 0 0) (by rw [fanSize sz]) (last sz) (by
    rintro _ ⟨k,lt,b,c,rfl⟩ cmp
    exact Nat.not_le_of_lt lt (fanOrder sz cmp).1)
  have eighth := add (t:=8) (pair z (green 2)) (by rw [pairSize sz]; exact Nat.le_refl 8) ninth (by
    rintro _ (rfl|⟨_,_,_,_,rfl⟩) <;> exact avoidChain sz)
  exact add (t:=7) (pair z (M 0)) (by rw [pairSize sz]; exact Nat.le_refl 7) eighth (by
    rintro _ (rfl|rfl|⟨_,_,_,_,rfl⟩)
    · exact fun cmp => EChain.blue_not_stem _ 2 (pairOrder sz (.stem 2 (by decide)) cmp)
    · exact avoidMark sz
    exact avoidMark sz)

private theorem bodyCases (h : Body z T) :
    ∃ n, ∃ xs : Fin n → Bi, T = frame z xs ∧ ∀ i, Tiny (xs i) := by
  rcases h with rfl|rfl|rfl|⟨_,_,_,_,rfl⟩
  · exact ⟨1,_,rfl,fun _ => .marked⟩
  · exact ⟨1,_,rfl,fun _ => .stem 2 (by decide)⟩
  · exact ⟨_,_,rfl,sideTiny _ _ _⟩
  exact ⟨_,_,rfl,sideTiny _ _ _⟩

private theorem noLongHigh (s : Setup p q a z y) : ¬ Enters (unary B y) (high z) := by
  have under {T : Bi} (h : Enters (unary B y) (unary C T)) : Enters (unary B y) T := by
    rcases (constructorLaw ..).mp h with ⟨bad,_⟩|⟨_,dive⟩
    · contradiction
    exact dive
  intro cmp
  have le := EChain.mono (under (under cmp))
  rw [s.long,s.size] at le
  omega

private theorem highGood (s : Setup p q a z y) : Good a (high z) ∧ Enters z (high z) := by
  refine ⟨Good.node (cs:=fun _ : Fin 1 => unary C z) (fun _ =>
    Good.node (cs:=fun _ : Fin 1 => z) (fun _ => s.tag)),?_⟩
  exact EJ.into (EJ.rootChild (a:=fun _ : Fin 1 => z) 0)
    (EJ.rootChild (a:=fun _ : Fin 1 => unary C z) 0)

theorem preliminary (s : Setup p q a z y) :
    Run 5 8589934589 (fun T => Good a T ∧ Enters z T) := by
  have sixth := add (t:=6) (high z) (by rw [high,unarySize,unarySize,s.size]) (body s.size)
    (by
      intro T h
      obtain ⟨_,_,rfl,ok⟩ := bodyCases h
      exact noHigh s.size ok)
  have fifth := add (t:=5) (unary B y) s.long.le sixth (by
    rintro T (rfl|h)
    · exact noLongHigh s
    obtain ⟨_,_,rfl,ok⟩ := bodyCases h
    exact noExtra s ok)
  obtain ⟨xs,ok,len,form⟩ := fifth
  refine ⟨xs,ok,len,?_⟩
  intro T h
  rcases form T h with rfl|rfl|h
  · exact ⟨s.extra,s.contains⟩
  · exact highGood s
  obtain ⟨_,_,rfl,small⟩ := bodyCases h
  exact frameGood s small

theorem liftReady (s : Setup p q a z y) :
    ∃ xs : List Small.Bi, TreeLegal 5 xs ∧ xs.length = 8589934589 ∧
      ∀ T∈xs, DGoal.Eligible p T ∧ Small.E q T := by
  obtain ⟨xs,ok,len,form⟩ := preliminary s
  have legal : TreeLegal 5 (xs.map real) :=
    transfer real (fun e => (NativeBranches.exact ..).mpr e) (fun _ => Nat.le_refl _) ok
  refine ⟨_,legal,by rwa [List.length_map],?_⟩
  intro T h
  obtain ⟨X,m,rfl⟩ := List.mem_map.mp h
  exact readyAt s (form _ m).1 (form _ m).2

#print axioms liftReady
end TreeThree.T5
