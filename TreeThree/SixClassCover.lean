import TreeThree.SixGoal

/-! Every sixth move carrying the remaining fourth pattern lies below
the double stem or one of the two branched alternatives. -/
namespace TreeThree.SixClass
open NativeBranches FundingShapes
open TreeResearch GlobalExchange
open Small (E hit)
open DModel (Obj raw view)
open DGoal (Eligible F L)
open EJPrelude (M blocker)
open T5 (Setup)
open SixGoal (branch)

variable {p q X : Small.Bi} {a z w y : Bi}

/-- Two green ancestors above the untouched four-vertex pattern. -/
noncomputable def double (z : Bi) := real (T5.high z)

theorem doubleSize (sz : z.nodes.length=4) : (double z).n=6 := by
  change (T5.high z).nodes.length=6
  rw [T5.high,T5.unarySize,T5.unarySize,sz]

theorem branchSize (sz : z.nodes.length=4) (k : Fin 2) : (branch z k).n=6 := by
  change (T5.pair z (leaf k)).nodes.length=6
  rw [T5.pair,T5.frameSize sz]
  simp [List.finRange,List.ofFn_succ]
  rfl

theorem doubleAllowed (s : Setup p q a z y) :
    Fifth.allowed hit p (real (unary B y)) (double z) := by
  have good : T5.Good a (T5.high z) :=
    T5.Good.node (cs:=fun _ : Fin 1 => unary C z) (fun _ =>
      T5.Good.node (cs:=fun _ : Fin 1 => z) (fun _ => s.tag))
  have sub : Enters z (T5.high z) := EJ.into (EJ.rootChild (a:=fun _ : Fin 1 => z) 0)
    (EJ.rootChild (a:=fun _ : Fin 1 => unary C z) 0)
  refine ⟨(T5.readyAt s good sub).1,?_⟩
  have under {T : Bi} (h : Enters (unary B y) (unary C T)) : Enters (unary B y) T := by
    rcases (constructorLaw ..).mp h with ⟨bad,_⟩|⟨_,dive⟩
    · contradiction
    exact dive
  intro e
  have cmp : Enters (unary B y) (T5.high z) := (NativeBranches.exact ..).mpr e
  have le := EChain.mono (under (under cmp))
  rw [s.long,s.size] at le
  omega

private theorem blueSize (X : Bi) : (unary B X).nodes.length=X.nodes.length+1 := by
  rw [unary,GoucherSize.sizeGraft]
  simp [List.finRange,List.ofFn_succ]
  omega

private theorem clear {u : Bi} (s : T5.Good a (unary B u)) : ¬ EJ.Has u := by
  intro e
  exact s.1 ((constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ h => h,fun _ => e⟩))

/-- Avoiding the fifth move bounds each blue component by the
remaining four-vertex pattern, even inside a larger tree. -/
theorem smallBlue {U : Bi} (s : Setup p q a (unary B w) y)
    (side : p=F ∨ p=L) (plain : ¬ EJ.Has U)
    (avoid : ¬ E p (real (unary B U))) (short : ¬ Enters (unary B y) (unary B U)) :
    Enters (unary B U) (unary B w) := by
  have len : U.nodes.length < y.nodes.length := by
    apply Nat.lt_of_not_ge
    intro le
    exact short (Ladder.liftBlue (PayloadOrder.reflect side (clear s.extra) plain
      (T5.readyAt s s.extra s.contains).1.2 avoid le))
  have u := s.size
  have v := s.long
  rw [blueSize] at u v
  exact Ladder.liftBlue (PayloadOrder.reflect side plain (clear s.tag) avoid
    (T5.readyAt s s.tag (EChain.self _)).1.2 (by omega))

private theorem pairInto {n : Nat} {xs : Fin n → Bi} {i j : Fin n}
    (ne : i ≠ j) (cmp : Enters z (xs i)) :
    ∃ k, Enters (T5.pair z (leaf k)) (graft C xs) := by
  have sub : ∃ k, Enters (leaf k) (xs j) := by
    by_cases hit : EJ.Has (xs j)
    · exact ⟨B,hit⟩
    exact ⟨C,DModel.green hit⟩
  obtain ⟨k,side⟩ := sub
  refine ⟨k,(constructorLaw ..).mpr (.inl ⟨rfl,Fin.cases i (fun _ => j),?_,?_⟩)⟩
  · intro a b e
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · exact (ne e).elim
    · exact (ne e.symm).elim
    exact congrArg Fin.succ (Subsingleton.elim _ _)
  intro a
  cases a using Fin.cases
  · exact cmp
  exact side

private theorem stemInto {n : Nat} {xs : Fin n → Bi}
    (cmp : Enters (unary B w) (graft C xs)) :
    Enters (unary C (unary B w)) (graft C xs) := by
  rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,sub⟩
  · contradiction
  exact (constructorLaw ..).mpr (.inl ⟨rfl,fun _ => i,
    fun _ _ _ => Subsingleton.elim (α:=Fin 1) _ _,fun _ => sub⟩)

private theorem liftGreen {u v : Bi} (h : Enters u v) : Enters (unary C u) (unary C v) :=
  (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ e => e,fun _ => h⟩)

private theorem unaryCase {U : Obj}
    (s : Setup p q a (unary B w) y) (side : p=F ∨ p=L)
    (avoid : ¬ E p (real (raw U))) (short : ¬ Enters (unary B y) (raw U))
    (cmp : Enters (unary B w) (raw U)) :
    Enters (unary C (raw U)) (T5.high (unary B w)) ∨
      Enters (T5.high (unary B w)) (unary C (raw U)) := by
  have up : Enters (unary B w) (unary C (unary B w)) :=
    EJ.rootChild (a:=fun _ : Fin 1 => unary B w) 0
  cases U with
  | bare => exact .inl (liftGreen (EJ.into s.blue up))
  | blue U plain => exact .inl (liftGreen (EJ.into (smallBlue s side plain avoid short) up))
  | one xs => exact .inr (liftGreen (stemInto cmp))

theorem cover (s : Setup p q a (unary B w) y) (side : p=F ∨ p=L)
    (legal : Fifth.allowed hit p (real (unary B y)) X)
    (cap : X.n ≤ 6) (mark : E (real (unary B w)) X) :
    E X (double (unary B w)) ∨ ∃ k, E X (branch (unary B w) k) := by
  have size := s.size
  have flip {V : Small.Bi} (sz : V.n=6) (e : E V X) : E X V :=
    DUnique.reverse e (by have := ProfileTrees.mono e; omega)
  obtain ⟨f,g⟩ := DModel.original legal.1.1
  have cmp := (NativeBranches.exact ..).mpr (ProfileTrees.law.trans mark f)
  have avoid : ¬ E p (real (raw (view X))) := fun h => legal.1.2 (ProfileTrees.law.trans h g)
  have short : ¬ Enters (unary B y) (raw (view X)) :=
    fun h => legal.2 (ProfileTrees.law.trans ((NativeBranches.exact ..).mp h) g)
  have go {T : Bi} (h : Enters (raw (view X)) T) : E X (real T) :=
    ProfileTrees.law.trans f ((NativeBranches.exact ..).mp h)
  have back {T : Bi} (h : Enters T (raw (view X))) : E (real T) X :=
    ProfileTrees.law.trans ((NativeBranches.exact ..).mp h) g
  have up : Enters (unary B w) (T5.high (unary B w)) :=
    EJ.into (EJ.rootChild (a:=fun _ : Fin 1 => unary B w) 0)
      (EJ.rootChild (a:=fun _ : Fin 1 => unary C (unary B w)) 0)
  generalize view X = t at cmp avoid short go back
  cases t with
  | bare => exact .inl (go (EJ.into s.blue up))
  | blue U plain => exact .inl (go (EJ.into (smallBlue s side plain avoid short) up))
  | @one n xs =>
    rw [raw] at cmp avoid short go back
    rcases (constructorLaw ..).mp cmp with ⟨bad,_⟩|⟨i,sub⟩
    · contradiction
    by_cases other : ∃ j, i ≠ j
    · obtain ⟨j,ne⟩ := other
      obtain ⟨k,e⟩ := pairInto (xs:=fun i => raw (xs i)) ne sub
      exact .inr ⟨k,flip (branchSize size k) (back e)⟩
    have all : ∀ j, i=j := fun j => Classical.byContradiction (fun e => other ⟨j,e⟩)
    have inc := EJ.rootChild (a:=fun j => raw (xs j)) i
    have single : graft C (fun j => raw (xs j)) = unary C (raw (xs i)) := by
      cases n with
      | zero => exact i.elim0
      | succ n =>
        have none : n=0 := by
          by_contra bad
          have e := (all 0).symm.trans (all (⟨1,by omega⟩ : Fin (n+1)))
          exact (by have := congrArg Fin.val e; simp at this)
        subst n
        exact congrArg (graft C) (funext fun j => congrArg (fun j => raw (xs j)) (all j).symm)
    rw [single] at go back
    rcases unaryCase (U:=xs i) s side
      (fun e => avoid (ProfileTrees.law.trans e ((NativeBranches.exact ..).mp inc)))
      (fun e => short (EJ.into e inc)) sub with h|h
    · exact .inl (go h)
    exact .inl (flip (doubleSize size) (back h))

#print axioms cover
#print axioms doubleAllowed
end TreeThree.SixClass
