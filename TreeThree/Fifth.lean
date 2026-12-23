import TreeThree.LadderSmall

/-! The fifth move in each possible colour game is forced. The preceding
Ladder comparison excludes the low moves and T5Short excludes the
green extension of the remaining fourth pattern. -/
namespace TreeThree.Fifth
open NativeBranches FundingShapes
open TreeResearch GlobalExchange
open Small (E)
open DModel (Obj raw view)
open DGoal (Eligible F L Safe)
open T5 (Setup)
open EJPrelude (M blocker)
open DPrelude (green)
open Phase (Best)

def link (p q : Small.Bi) := (p = F ∧ q = L) ∨ (p = L ∧ q = F)

theorem hasOther {p q X : Small.Bi} {pre tail : List Small.Bi} (side : link p q)
    (opt : Best 5 (Eligible p) (pre ++ X :: tail)) (short : pre.length ≤ 2) : E q X := by
  by_contra no
  have ax := opt.2.1 X (List.mem_append_right pre (.head _))
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Ladder.early (.inl rfl) opt short ⟨ax,no⟩
  exact Ladder.early (.inr rfl) opt short ⟨⟨ax.1,no⟩,ax.2⟩

private theorem blueSize (X : Bi) : (unary B X).nodes.length = 1 + X.nodes.length := by
  rw [unary,GoucherSize.sizeGraft]
  simp [List.finRange,List.ofFn_succ]

theorem liftAt {p q X : Small.Bi} {a w y : Bi} (s : Setup p q a (unary B w) y)
    (side : p = F ∨ p = L) (ok : Eligible p X) (five : X.n ≤ 5)
    (mark : E (real (unary B w)) X) :
    E X (real (unary B y)) ∨ E X (real (unary C (unary B w))) := by
  obtain ⟨f,g⟩ := DModel.original ok.1
  have len := (DModel.size ok.1).le.trans five
  have inside := (NativeBranches.exact ..).mpr (ProfileTrees.law.trans mark f)
  have free : ¬ E p (real (raw (view X))) := fun e => ok.2 (ProfileTrees.law.trans e g)
  have go (z : Bi) (cmp : Enters (raw (view X)) z) : E X (real z) :=
    ProfileTrees.law.trans f ((NativeBranches.exact ..).mp cmp)
  generalize view X = t at len inside free go
  cases t with
  | bare => exact .inl (go _ (EJ.hasRoot _))
  | blue U clear =>
    have target := (T5.readyAt s s.extra s.contains).1
    have plain : ¬ EJ.Has y := fun e => s.extra.1 ((constructorLaw ..).mpr
      (.inl ⟨rfl,id,fun _ _ h => h,fun _ => e⟩))
    have h : U.nodes.length ≤ y.nodes.length := by
      have z := s.long
      rw [blueSize] at z
      rw [raw,blueSize] at len
      omega
    exact .inl (go _ (Ladder.liftBlue (PayloadOrder.reflect side clear plain free target.2 h)))
  | one xs =>
    rw [raw] at inside
    rcases (constructorLaw ..).mp inside with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    have up : Enters (unary C (unary B w)) (raw (.one xs)) :=
      (constructorLaw ..).mpr (.inl ⟨rfl,fun _ => i,
        fun _ _ _ => Subsingleton.elim (α:=Fin 1) _ _,fun _ => dive⟩)
    have rev := (NativeBranches.exact ..).mp up
    have lt := EChain.mono up
    have sideSize : (unary C (unary B w)).nodes.length = 5 := by rw [T5.unarySize,s.size]
    have eq : (unary C (unary B w)).nodes.length = (raw (.one xs)).nodes.length := by omega
    exact .inr (go _ ((NativeBranches.exact ..).mpr (DUnique.reverse rev eq)))

theorem unique {p q X : Small.Bi} {a w y : Bi} {tail : List Small.Bi}
    (s : Setup p q a (unary B w) y) (side : link p q) (rev : E (real (unary B w)) q)
    (gap : 1 + T5Short.cost p (unary B w) < DFour.residual p)
    (opt : Best 5 (Eligible p) (X :: tail)) :
    E X (real (unary B y)) ∧ E (real (unary B y)) X := by
  have pre := hasOther (pre:=[]) (X:=X) (tail:=tail) side opt (by decide)
  have which : p = F ∨ p = L := side.imp And.left And.left
  rcases liftAt s which (opt.2.1 X (.head _)) opt.1.1 (ProfileTrees.law.trans rev pre) with h|h
  · have ok := (T5.readyAt s s.extra s.contains).1
    obtain ⟨Y,m,e,_⟩ := MustPlay.initial opt ok s.long.le
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨h,e⟩
    exact (opt.1.2.1 _ m (ProfileTrees.law.trans h e)).elim
  have len : (X::tail).length = DFour.residual p := opt.2.2
  have cap : tail.length ≤ T5Short.cost p (unary B w) :=
    (peakSpec 6 (T5Short.allowed p (unary B w))).2 tail opt.1.2.2 fun T m =>
      ⟨opt.2.1 _ (.tail _ m),fun e => opt.1.2.1 _ m (ProfileTrees.law.trans h e)⟩
  rw [List.length_cons] at len
  omega

noncomputable def chain5 := real (unary B (green 3))
noncomputable def stars5 := real (unary B T5.starTop)

theorem choice {p X : Small.Bi} {tail : List Small.Bi} (which : p = F ∨ p = L)
    (opt : Best 5 (Eligible p) (X::tail)) :
    (p = F ∧ E X chain5 ∧ E chain5 X) ∨ (p = L ∧ E X stars5 ∧ E stars5 X) := by
  rcases which with rfl | rfl
  · left
    refine ⟨rfl,unique T5.chain (.inl ⟨rfl,rfl⟩) ?_ T5Short.strict.1 opt⟩
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  right
  refine ⟨rfl,unique T5.stars (.inr ⟨rfl,rfl⟩) ?_ T5Short.strict.2 opt⟩
  rw [←Patterns.realize_eq]
  exact Alphabet.fits_iff.mp (by decide +kernel)

#print axioms hasOther
#print axioms unique
#print axioms choice
end TreeThree.Fifth
