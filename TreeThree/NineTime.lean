import TreeThree.EightFinal

/-! Every permitted marked tree after turn eight can be extended by
one vertex. A maximum cannot begin with a properly extendible move. -/
namespace TreeThree.NineTime
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open T5 (frame arms)
open Eight (choice permit)
open Small (E hit)
open MixedOrder (Fits frameEnter main)
open Phase (Best)
open DModel (raw view)

variable {p Y T : Small.Bi} {w X : Bi} {xs : List Small.Bi}

/-- If an allowed tree contained the first tree strictly, we could
prepend it and delay the entire play by one turn. -/
theorem maximal {s : Nat} {A : Opening.Game} {U : Small.Bi}
    (opt : Best s A (T::xs)) (ok : A U) (fit : U.n ≤ s) (sub : E T U) : E U T := by
  by_contra no
  have play : TreeLegal s (U::T::xs) := by
    refine ⟨fit,?_,relax opt.1 (Nat.le_succ s)⟩
    intro V m
    rcases List.mem_cons.mp m with rfl|m
    · exact no
    exact fun e => opt.1.2.1 _ m (ProfileTrees.law.trans sub e)
  have le := (peakSpec s A).2 _ play (by
    intro V m
    rcases List.mem_cons.mp m with rfl|m
    · exact ok
    exact opt.2.1 _ m)
  rw [List.length_cons,opt.2.2] at le
  exact Nat.not_succ_le_self _ le

theorem existsFirst (r : Shift.Order p Y w) (best : Best 9 (permit hit p Y w .bgg) xs) :
    ∃ T ys, xs = T::ys := by
  obtain ⟨ok,sz⟩ := EightChain.splitValid r
  exact Phase.starts best ok sz.le

theorem prependEight (r : Shift.Order p Y w) (opt : Best 9 (permit hit p Y w .bgg) xs) :
    Best 8 (ShiftReplay.Moves p Y w) (choice (unary B w) .bgg :: xs) := by
  obtain ⟨ok,sz⟩ := Eight.valid r _ EightClocks.full
  refine ⟨⟨sz.le,fun _ m => (opt.2.1 _ m).2,opt.1⟩,?_,?_⟩
  · intro U m
    rcases List.mem_cons.mp m with rfl|m
    · exact ok
    exact (opt.2.1 _ m).1
  change (_ :: xs).length = SevenClocks.value hit p Y (unary B w) 0 0
  rw [List.length_cons,EightClocks.split EightFinal.single r,Nat.add_comm]
  exact congrArg (1+·) opt.2.2

theorem marked (r : Shift.Order p Y w)
    (opt : Best 9 (permit hit p Y w .bgg) (T::xs)) : E (real (unary B w)) T := by
  obtain ⟨q,h,sub⟩ : ∃ q, Fifth.link p q ∧ E (real (unary B w)) q := by
    rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨_,.inl ⟨rfl,rfl⟩,DUnique.reverse T5.chain.require rfl⟩
    exact ⟨_,.inr ⟨rfl,rfl⟩,DUnique.reverse T5.stars.require rfl⟩
  have time : 9 ≤ Ladder.horizon := by
    have := Fifth.span
    have := SafeBoost.priorSize
    omega
  exact ProfileTrees.law.trans sub (Fifth.occurs
    (pre:=[Y,SixClass.double (unary B w),Seven.leaves (unary B w) 0 0,choice (unary B w) .bgg])
    (tail:=xs) h (EightTime.attach r (prependEight r opt)) time)

variable {n : Nat} {ys : Fin n → Bi}

theorem few (b : Has X) (clear : ∀ i, ¬Has (ys i))
    (no : ¬ Enters (EightCover.shape (unary B w) .bgg) (frame (unary B w) (arms X ys))) :
    n ≤ 1 := by
  by_contra! large
  apply no
  apply frameEnter
  have le : 3 ≤ n+1 := by omega
  refine ⟨Fin.castLE le,fun _ _ e => Fin.ext (congrArg (Fin.val (n:=n+1)) e),?_⟩
  intro i
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact b
  · exact DModel.green (clear ⟨0,by omega⟩)
  exact DModel.green (clear ⟨1,by omega⟩)

theorem blue (r : Shift.Order p Y w) (b : Has X) (g : Shift.Clean X ∨ X = unary B w)
    (clear : ∀ i, ¬Has (ys i)) (le : n ≤ 1) :
    permit hit p Y w .bgg (real (frame (unary B w) (arms X ys))) := by
  constructor
  · rcases g with c|rfl
    · exact Eight.blue r X ys clear b c
    exact ShiftGood.valid r (.twin ys clear)
  intro cmp
  have lim : Enters (unary B w) X → Enters X (unary B w) := by
    rcases g with c|rfl
    · exact fun e => (c.avoid r.payload e).elim
    exact id
  have high : 3 ≤ n+1 := (EightGreen.shortMatch (xs:=EightCover.three (leaf B))
    r.payload.size (EightGreen.armLimit clear lim) ((NativeBranches.exact ..).mpr cmp)).le
  omega

theorem pure (r : Shift.Order p Y w) (clear : ∀ i, ¬Has (ys i)) :
    permit hit p Y w .bgg (real (frame (unary B w) ys)) :=
  ⟨Eight.plain r ys clear,fun e => (EightChain.safePure r.payload clear).1
    ((NativeBranches.exact ..).mpr e)⟩

def Extend (p Y : Small.Bi) (w t : Bi) :=
  ∃ u : Bi, permit hit p Y w .bgg (real u) ∧ Enters t u ∧
    u.nodes.length = t.nodes.length+1

private theorem blueMore (r : Shift.Order p Y w) (b : Has X)
    (g : Shift.Clean X ∨ X = unary B w) (clear : ∀ i, ¬Has (ys i))
    (no : ¬ Enters (EightCover.shape (unary B w) .bgg) (frame (unary B w) (arms X ys))) :
    Extend p Y w (frame (unary B w) (arms X ys)) := by
  have h := few b clear no
  have cases : n=0 ∨ n=1 := by omega
  rcases cases with rfl|rfl
  · let vs : Fin 1 → Bi := fun _ => leaf C
    refine ⟨_,blue (ys:=vs) r b g (fun _ => Eight.green) (by decide),?_,?_⟩
    · apply frameEnter
      exact MixedOrder.add (xs:=ys) (ys:=vs)
        ⟨Fin.elim0,fun {i} => i.elim0,fun i => i.elim0⟩ X
    rw [T5.frameSize r.payload.size,T5.frameSize r.payload.size]
    simp only [List.finRange,List.map_ofFn]
    simp only [List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil,Function.comp_def,
      T5.main,T5.slot,vs,show (leaf C).nodes.length = 1 from rfl]
    omega
  let vs : Fin 1 → Bi := fun i => unary C (ys i)
  have ok (i) : ¬ Has (vs i) := by
    intro m
    obtain ⟨_,t⟩ := hasNode.mp m
    exact clear i t
  refine ⟨_,blue r b g ok (by decide),?_,?_⟩
  · apply frameEnter
    exact MixedOrder.add (xs:=ys) (ys:=vs)
      ⟨id,Function.injective_id,fun i => SevenArms.up _⟩ X
  rw [T5.frameSize r.payload.size,T5.frameSize r.payload.size]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil,Function.comp_def,
    T5.main,T5.slot,vs,T5.unarySize]
  omega

private theorem bigger (r : Shift.Order p Y w) (u : Shift.Mark)
    (no : ¬ Enters (EightCover.shape (unary B w) .bgg) (Shift.shape w false u)) :
    Extend p Y w (Shift.shape w false u) := by
  cases u with
  | root =>
    refine ⟨_,pure (ys:=Greens.gs 0) r (fun i => i.elim0),main _,?_⟩
    rw [T5.frameSize r.payload.size,Shift.shape,r.payload.size]
    rfl
  | plain xs clear =>
    have ok := EightGreen.greenArms clear
    refine ⟨_,pure r ok,frameEnter (ShiftOrder.skip
      ⟨id,Function.injective_id,fun i => EChain.self (xs i)⟩ _) _,?_⟩
    rw [Shift.shape,if_neg (by decide),T5.frameSize r.payload.size,T5.frameSize r.payload.size]
    simp only [List.finRange,List.map_ofFn]
    simp only [List.ofFn_succ,Function.comp_def,T5.main,T5.slot,
      List.sum_cons,show (leaf C).nodes.length = 1 from rfl]
    omega
  | side xs clear X b c => exact blueMore r b (.inl c) clear no
  | twin xs clear => exact blueMore r (hasRoot _) (.inr rfl) clear no

/-- No turn limit is needed for the extension itself. -/
theorem extend (r : Shift.Order p Y w) (ok : permit hit p Y w .bgg T)
    (has : E (real (unary B w)) T) :
    ∃ U, permit hit p Y w .bgg U ∧ E T U ∧ U.n = T.n + 1 := by
  obtain ⟨f,g⟩ := DModel.original ok.1.1.1.1.1
  rcases ShiftClass.classify r ok.1 with low|⟨u,l,k⟩
  · exact (low.2 ((NativeBranches.exact ..).mpr (ProfileTrees.law.trans has f))).elim
  have toT := ProfileTrees.law.trans ((NativeBranches.exact ..).mp l) g
  have fromT := ProfileTrees.law.trans f ((NativeBranches.exact ..).mp k)
  obtain ⟨D,h,e,sz⟩ := bigger r u (fun cmp =>
    ok.2 (ProfileTrees.law.trans ((NativeBranches.exact ..).mp cmp) toT))
  have eq : (Shift.shape w false u).nodes.length = T.n :=
    Nat.le_antisymm (ProfileTrees.mono toT) (ProfileTrees.mono fromT)
  exact ⟨real D,h,ProfileTrees.law.trans fromT ((NativeBranches.exact ..).mp e),
    sz.trans (congrArg (·+1) eq)⟩

theorem first (r : Shift.Order p Y w) (opt : Best 9 (permit hit p Y w .bgg) (T::xs)) :
    E (real (unary B w)) T ∧ T.n = 9 := by
  have has := marked r opt
  have le : T.n ≤ 9 := opt.1.1
  refine ⟨has,?_⟩
  by_contra ne
  obtain ⟨U,h,sub,eq⟩ := extend r (opt.2.1 T (.head _)) has
  have bad := ProfileTrees.mono (maximal opt h (by omega) sub)
  omega

open OpeningHC (D)
open SixClass (double)
open Seven (leaves)
open MultiOrder (Only paint)
open Phase (Divided)
open FriedmanOrderBridge (TREE)

def Starts (xs : List Small.Bi) :=
  ∃ x y a b c d U T tail p Y w, xs=x::y::a::b::c::d::U::T::tail ∧
    (E x D.1 ∧ E D.1 x) ∧ (E y D.2 ∧ E D.2 y) ∧
    Shift.Order p Y w ∧ DFour.Wins p ∧ (E a p ∧ E p a) ∧ (E b Y ∧ E Y b) ∧
    (E c (double (unary B w)) ∧ E (double (unary B w)) c) ∧
    (E d (leaves (unary B w) 0 0) ∧ E (leaves (unary B w) 0 0) d) ∧
    U.n = 8 ∧ (E U (choice (unary B w) .bgg) ∧ E (choice (unary B w) .bgg) U) ∧
    E (real (unary B w)) T ∧ T.n = 9 ∧ Best 9 (permit hit p Y w .bgg) (T::tail)

theorem forced (h : EightFinal.Starts xs) : Starts xs := by
  obtain ⟨x,y,a,b,c,d,U,ys,p,Y,w,rfl,hx,hy,r,win,ea,eb,ec,ed,sz,eu,opt⟩ := h
  obtain ⟨T,tail,rfl⟩ := existsFirst r opt
  obtain ⟨sub,n⟩ := first r opt
  exact ⟨x,y,a,b,c,d,U,T,tail,p,Y,w,rfl,hx,hy,r,win,ea,eb,ec,ed,sz,eu,sub,n,opt⟩

theorem three {xs : List (TreeResearch.Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (first : TreeResearch.Tree 3) (d : Fin 3) (ys : List Small.Bi) (a : Fin 2)
      (p : List Small.Bi) (tail : List (TreeResearch.Tree 1)),
      xs = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = p ++ tail.map (MultiOrder.mono 1) ∧
      Starts p ∧ Divided 0 p tail := by
  obtain ⟨first,d,ys,a,p,tail,eq,size,pure,v,start,div⟩ := EightFinal.three legal opt
  exact ⟨first,d,ys,a,p,tail,eq,size,pure,v,forced start,div⟩

#print axioms three
#print axioms maximal
#print axioms marked
#print axioms extend
#print axioms first
end TreeThree.NineTime
