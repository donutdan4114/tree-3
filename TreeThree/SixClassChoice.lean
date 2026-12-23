import TreeThree.SixClassCover

/-! Six possible normalised openings through turn six before comparing
the branched alternatives. The comparison is isolated in SixGoal.Exclude. -/
namespace TreeThree.SixClass
open NativeBranches FundingShapes
open TreeResearch GlobalExchange
open Small (E hit)
open DGoal (Eligible F L)
open EJPrelude (M blocker)
open T5 (Setup)
open SixGoal (Exclude branch cost)
open Phase (Best)
open Fifth (chain5 stars5)
open Opening (Game)

variable {p q X Y Z : Small.Bi} {a z w y : Bi} {xs tail : List Small.Bi}

def Row (p Y : Small.Bi) (z : Bi) :=
  (p = F ∧ Y = chain5 ∧ z = M 2) ∨ (p = L ∧ Y = stars5 ∧ z = blocker)

def Candidate (z : Bi) (Z : Small.Bi) := Z = double z ∨ ∃ k, Z = branch z k

def allowed (A : Game) (p Y Z T : Small.Bi) := Fifth.allowed A p Y T ∧ ¬ E Z T

noncomputable def value (A : Game) (p Y Z : Small.Bi) := peak 7 (allowed A p Y Z)

theorem chains : Row F chain5 (M 2) := .inl ⟨rfl,rfl,rfl⟩
theorem stars : Row L stars5 blocker := .inr ⟨rfl,rfl,rfl⟩

theorem Row.follow (h : Row p Y z) : Fifth.Follow p Y :=
  h.imp (fun e => ⟨e.1,e.2.1⟩) (fun e => ⟨e.1,e.2.1⟩)

theorem aRow (h : Fifth.Follow p Y) : ∃ z, Row p Y z := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,chains⟩
  exact ⟨_,stars⟩

theorem Row.size (h : Row p Y z) : z.nodes.length=4 := by
  rcases h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> rfl

theorem branchAllowed (s : Setup p q a z y) (k : Fin 2) :
    Fifth.allowed hit p (real (unary B y)) (branch z k) := by
  have tiny : ∀ _ : Fin 1, DPrelude.Tiny (leaf k) := by
    intro i
    rcases OpeningMark.bit k with rfl|rfl
    · exact .blue
    exact .stem 0 (by decide)
  obtain ⟨good,sub⟩ := T5.frameGood (xs:=fun _ : Fin 1 => leaf k) s tiny
  exact ⟨(T5.readyAt s good sub).1, fun e =>
    T5.noExtra (xs:=fun _ : Fin 1 => leaf k) s tiny ((NativeBranches.exact ..).mpr e)⟩

theorem valid (h : Row p Y z) (m : Candidate z Z) :
    Fifth.allowed hit p Y Z ∧ Z.n = 6 := by
  rcases m with rfl|⟨k,rfl⟩
  · refine ⟨?_,doubleSize h.size⟩
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact doubleAllowed T5.chain
    exact doubleAllowed T5.stars
  refine ⟨?_,branchSize h.size k⟩
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact branchAllowed T5.chain k
  exact branchAllowed T5.stars k

/-- Restore the fifth move, including its budget and all exclusions.
No assumption that this branch wins globally is needed. -/
theorem prepend (h : Fifth.Follow p Y) (opt : Best 6 (Fifth.allowed hit p Y) xs) :
    Best 5 (Eligible p) (Y::xs) := by
  obtain ⟨_,legal,sz⟩ := Fifth.ok h
  refine ⟨⟨sz.le,fun _ m => (opt.2.1 _ m).2,opt.1⟩,?_,?_⟩
  · intro T m
    rcases List.mem_cons.mp m with rfl|m
    · exact legal
    exact (opt.2.1 _ m).1
  change (Y::xs).length=DFour.residual p
  rw [List.length_cons,Fifth.exactResidual h,Nat.add_comm]
  exact congrArg (1+·) opt.2.2

private theorem markedCover (s : Setup p q a (unary B w) y)
    (h : Row p (real (unary B y)) (unary B w))
    (side : Fifth.link p q) (rev : E (real (unary B w)) q)
    (opt : Best 6 (Fifth.allowed hit p (real (unary B y))) (X::tail)) :
    ∃ Z, Candidate (unary B w) Z ∧ E X Z := by
  have mark := Fifth.hasOther (pre:=[real (unary B y)]) (X:=X) (tail:=tail) side
    (prepend h.follow opt) (by simp)
  have which : p=F ∨ p=L := side.imp And.left And.left
  rcases cover s which (opt.2.1 _ (.head _)) opt.1.1 (ProfileTrees.law.trans rev mark)
      with e|⟨k,e⟩
  · exact ⟨_,.inl rfl,e⟩
  exact ⟨_,.inr ⟨k,rfl⟩,e⟩

/-- An optimal sixth term is one of three specific full-size trees,
up to vertex numbering. -/
theorem choice (h : Row p Y z) (opt : Best 6 (Fifth.allowed hit p Y) (X::tail)) :
    ∃ Z, Candidate z Z ∧ E X Z ∧ E Z X := by
  have covered : ∃ Z, Candidate z Z ∧ E X Z := by
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · refine markedCover T5.chain chains (.inl ⟨rfl,rfl⟩) ?_ opt
      rw [←Patterns.realize_eq]
      exact Alphabet.fits_iff.mp (by decide +kernel)
    refine markedCover T5.stars stars (.inr ⟨rfl,rfl⟩) ?_ opt
    rw [←Patterns.realize_eq]
    exact Alphabet.fits_iff.mp (by decide +kernel)
  obtain ⟨Z,m,e⟩ := covered
  obtain ⟨ok,sz⟩ := valid h m
  obtain ⟨U,u,a,_⟩ := MustPlay.initial opt ok sz.le
  rcases List.mem_cons.mp u with rfl|u
  · exact ⟨Z,m,e,a⟩
  exact (opt.1.2.1 U u (ProfileTrees.law.trans e a)).elim

theorem afterChoice (opt : Best 6 (Fifth.allowed hit p Y) (X::tail))
    (f : E X Z) (g : E Z X) : Best 7 (allowed hit p Y Z) tail := by
  have rest := MustPlay.suffix (pre:=[X]) (tail:=tail) opt
  have eq : MustPlay.remaining (Fifth.allowed hit p Y) [X] = allowed hit p Y Z := by
    funext T
    apply propext
    refine ⟨fun ⟨a,b⟩ => ⟨a,fun e => b X (.head _) (ProfileTrees.law.trans f e)⟩,?_⟩
    rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro U m e
    obtain rfl := List.mem_singleton.mp m
    exact b (ProfileTrees.law.trans g e)
  rw [eq] at rest
  exact rest

theorem afterSix (h : Row p Y z) (opt : Best 6 (Fifth.allowed hit p Y) xs) :
    ∃ X Z tail, xs = X::tail ∧ Candidate z Z ∧ E X Z ∧ E Z X ∧
      Best 7 (allowed hit p Y Z) tail ∧ Fifth.value hit p Y = 1 + value hit p Y Z := by
  obtain ⟨ok,sz⟩ := valid h (.inl rfl)
  obtain ⟨X,tail,rfl⟩ := Phase.starts opt ok sz.le
  obtain ⟨Z,m,f,g⟩ := choice h opt
  have rest := afterChoice opt f g
  refine ⟨X,Z,tail,rfl,m,f,g,rest,?_⟩
  change peak 6 (Fifth.allowed hit p Y) = 1 + peak 7 (allowed hit p Y Z)
  rw [←opt.2.2,←rest.2.2,List.length_cons,Nat.add_comm]

theorem cap {A : Game} (h : Row p Y z) (m : Candidate z Z) (inc : ∀ T, hit T → A T) :
    1 + value A p Y Z ≤ Fifth.value A p Y := by
  obtain ⟨legal,sz⟩ := valid h m
  obtain ⟨xs,good,perm,len⟩ := (peakSpec 7 (allowed A p Y Z)).1
  have play : TreeLegal 6 (Z::xs) := ⟨sz.le,fun _ k => (perm _ k).2,good⟩
  have lim := (peakSpec 6 (Fifth.allowed A p Y)).2 _ play (by
    intro T k
    rcases List.mem_cons.mp k with rfl|k
    · exact ⟨⟨⟨inc _ legal.1.1.1,legal.1.1.2⟩,legal.1.2⟩,legal.2⟩
    exact (perm _ k).1)
  rw [List.length_cons,len] at lim
  rw [Nat.add_comm]
  exact lim

noncomputable def best (A : Game) (p Y : Small.Bi) (z : Bi) :=
  max (value A p Y (double z))
    (max (value A p Y (branch z 0)) (value A p Y (branch z 1)))

theorem bestUpper {A : Game} (h : Row p Y z) (inc : ∀ T, hit T → A T) :
    1 + best A p Y z ≤ Fifth.value A p Y := by
  have a := cap h (Z:=double z) (.inl rfl) inc
  have b := cap h (Z:=branch z 0) (.inr ⟨0,rfl⟩) inc
  have c := cap h (Z:=branch z 1) (.inr ⟨1,rfl⟩) inc
  unfold best
  omega

theorem bestLower {A : Game} (m : Candidate z Z) : value A p Y Z ≤ best A p Y z := by
  unfold best
  rcases m with rfl|⟨k,rfl⟩
  · omega
  rcases OpeningMark.bit k with rfl|rfl
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

/-- Exact three-way split independent of the branched exclusions. -/
theorem split (h : Row p Y z) : Fifth.value hit p Y = 1 + best hit p Y z := by
  obtain ⟨xs,a,b,c⟩ := (peakSpec 6 (Fifth.allowed hit p Y)).1
  obtain ⟨_,Z,_,_,m,_,_,_,e⟩ := afterSix h ⟨a,b,c⟩
  exact Nat.le_antisymm (e ▸ Nat.add_le_add_left (bestLower m) 1)
    (bestUpper h (fun _ a => a))

theorem unique {Z : Small.Bi} (no : Exclude p Y z)
    (m : Candidate z Z) (eq : Fifth.value hit p Y = 1 + value hit p Y Z) : Z = double z := by
  rcases m with d|⟨k,rfl⟩
  · exact d
  have bad : 1 + value hit p Y (branch z k) < Fifth.value hit p Y := no k
  omega

theorem exactResidual (h : Row p Y z) (no : Exclude p Y z) :
    Fifth.value hit p Y = 1 + value hit p Y (double z) := by
  obtain ⟨xs,a,b,c⟩ := (peakSpec 6 (Fifth.allowed hit p Y)).1
  obtain ⟨_,Z,_,_,m,_,_,_,e⟩ := afterSix h ⟨a,b,c⟩
  rwa [unique no m e] at e

#print axioms choice
#print axioms afterSix
#print axioms split
#print axioms exactResidual
end TreeThree.SixClass
