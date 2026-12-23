import TreeThree.SixClassChoice
import TreeThree.SixClassPrefix
import TreeThree.SixReplay

/-! The sixth turn is a double green stem above the unplayed fourth
pattern. The statement uses a single colour permutation throughout. -/
namespace TreeThree.SixClass
open TreeResearch GlobalExchange
open Small (Bi E hit)
open DGoal (F L)
open EJPrelude (M blocker)
open Phase (Best Divided)
open Fifth (chain5 stars5)
open OpeningHC (D)
open MultiOrder (W Only paint)
open FriedmanOrderBridge (TREE)

variable {p X Y Z : Bi} {z : FundingShapes.Bi} {xs : List Bi}

theorem strict (h : Row p Y z) : SixGoal.Exclude p Y z := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact SixReplay.strict.1
  exact SixReplay.strict.2

theorem residual (h : Row p Y z) :
    Fifth.value hit p Y = 1 + value hit p Y (double z) := exactResidual h (strict h)

theorem sixth (h : Row p Y z) (opt : Best 6 (Fifth.allowed hit p Y) xs) :
    ∃ X tail, xs = X::tail ∧ E X (double z) ∧ E (double z) X ∧
      Best 7 (allowed hit p Y (double z)) tail := by
  obtain ⟨X,Z,tail,rfl,m,f,g,rest,e⟩ := afterSix h opt
  obtain rfl := unique (strict h) m e
  exact ⟨X,tail,rfl,f,g,rest⟩

/-- Restore the canonical sixth move to any optimal turn-seven history. -/
theorem prependSix (h : Row p Y z) (opt : Best 7 (allowed hit p Y (double z)) xs) :
    Best 6 (Fifth.allowed hit p Y) (double z :: xs) := by
  obtain ⟨a,n⟩ := valid h (.inl rfl)
  refine ⟨⟨n.le,fun _ m => (opt.2.1 _ m).2,opt.1⟩,?_,?_⟩
  · intro T m
    rcases List.mem_cons.mp m with rfl|m
    · exact a
    exact (opt.2.1 _ m).1
  change (double z::xs).length=Fifth.value hit p Y
  rw [List.length_cons,residual h,Nat.add_comm]
  exact congrArg (1+·) opt.2.2

def Starts (xs : List Bi) :=
  ∃ x y a b c tail p Y z, xs=x::y::a::b::c::tail ∧
    (E x D.1 ∧ E D.1 x) ∧ (E y D.2 ∧ E D.2 y) ∧
    Row p Y z ∧ DFour.Wins p ∧ (E a p ∧ E p a) ∧
    (E b Y ∧ E Y b) ∧ (E c (double z) ∧ E (double z) c) ∧
    Best 7 (allowed hit p Y (double z)) tail

theorem forced (starts : Fifth.Starts xs) : Starts xs := by
  obtain ⟨x,y,a,b,rest,p,Y,rfl,hx,hy,h,w,u,v,s,t,opt⟩ := starts
  obtain ⟨z,r⟩ := aRow h
  obtain ⟨c,tail,rfl,f,g,last⟩ := sixth r opt
  exact ⟨x,y,a,b,c,tail,p,Y,z,rfl,hx,hy,r,w,⟨u,v⟩,⟨s,t⟩,⟨f,g⟩,last⟩

theorem three {xs : List (Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (first : Tree 3) (d : Fin 3) (ys : List Bi) (a : Fin 2) (p : List Bi) (rest : List (Tree 1)),
      xs = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = p ++ rest.map (MultiOrder.mono 1) ∧
      Starts p ∧ Divided 0 p rest := by
  obtain ⟨first,d,ys,a,p,rest,eq,size,pure,v,start,div⟩ := Fifth.three legal opt
  exact ⟨first,d,ys,a,p,rest,eq,size,pure,v,forced start,div⟩

def opening (p Y Z : Bi) := [D.1,D.2,p,Y,Z]

theorem ready (h : Row p Y z) (m : Candidate z Z) : Prefix.Ready (opening p Y Z) := by
  obtain ⟨s1,s2,first,second,bad⟩ := Pairs.valid OpeningOne.member
  obtain ⟨s3,third,fp,sp⟩ := DFour.valid (Fifth.member h.follow)
  obtain ⟨_,⟨⟨fourth,fy,sy⟩,py⟩,s4⟩ := Fifth.ok h.follow
  obtain ⟨⟨⟨⟨fifth,fz,sz⟩,pz⟩,yz⟩,s5⟩ := valid h m
  refine ⟨?_,?_,D.1,[D.2,p,Y,Z],rfl,?_⟩
  · refine ⟨s1.le,?_,s2.le,?_,s3.le,?_,s4.le,?_,s5.le,by simp,trivial⟩
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    · exact ⟨bad,fp,fy,fz⟩
    · exact ⟨sp,sy,sz⟩
    · exact ⟨py,pz⟩
    exact yz
  · simp only [StandardTree.Permit,opening,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq]
    exact ⟨first,second,third,fourth,fifth⟩
  unfold Only
  decide +kernel

theorem clock (A : Opening.Game) (p Y Z : Bi) :
    Prefix.clock (opening p Y Z) A = 7 + value A p Y Z := by
  have eq : MustPlay.remaining A (opening p Y Z) = allowed A p Y Z := by
    funext T
    apply propext
    simp only [MustPlay.remaining,opening,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq,allowed,Fifth.allowed,Opening.after,ProfileTrees.E,Small.E]
    tauto
  unfold Prefix.clock
  rw [eq]
  rfl

theorem colour : W 0 = 7 + max (value hit F chain5 (double (M 2)))
    (value hit L stars5 (double blocker)) := by
  rw [Fifth.colour,residual chains,residual stars]
  omega

#print axioms sixth
#print axioms three
#print axioms colour
#print axioms clock
end TreeThree.SixClass
