import TreeThree.Seven

/-! The six normalized prefixes through turn seven have the same set
of maximizers at the colour, intermediate and unrestricted clocks. -/
namespace TreeThree.SixClass.Prefix
open TreeResearch GlobalExchange
open Small (Bi E hit)

/-- Extending an opening preserves the hypotheses for all comparisons. -/
theorem Ready.snoc {xs : List Bi} {X : Bi} (h : Ready xs)
    (legal : MustPlay.remaining hit xs X) (fit : X.n ≤ 2+xs.length) :
    Ready (xs++[X]) := by
  have play : TreeLegal (2+xs.length) [X] := ⟨fit,by simp,trivial⟩
  refine ⟨DecimalExchange.join h.legal play ?_,?_,?_⟩
  · intro x m y n
    obtain rfl := List.mem_singleton.mp n
    exact legal.2 x m
  · intro x m
    rcases List.mem_append.mp m with earlier|last
    · exact h.marked _ earlier
    obtain rfl := List.mem_singleton.mp last
    exact legal.1
  obtain ⟨x,tail,rfl,pure⟩ := h.first
  exact ⟨x,tail++[X],rfl,pure⟩

theorem remainingSnoc (A : Opening.Game) (xs : List Bi) (X T : Bi) :
    MustPlay.remaining A (xs++[X]) T ↔ MustPlay.remaining A xs T ∧ ¬ E X T := by
  simp only [MustPlay.remaining,List.mem_append,List.mem_singleton,or_imp,
    forall_and,forall_eq,ProfileTrees.E,Small.E]
  tauto

end TreeThree.SixClass.Prefix

namespace TreeThree.SevenClocks
open TreeResearch GlobalExchange
open Small (Bi E hit)
open DGoal (F L)
open EJPrelude (M blocker)
open Fifth (chain5 stars5)
open SixClass (Row double)
open Seven (leaves permit)
open MultiOrder (W)
open Opening (Game)
open OpeningLift (wide anyTree)
open BinarySplit (v)
open FriedmanOrderBridge (TREE)
open SixClass

variable {p Y : Bi} {z : FundingShapes.Bi} {i j : Fin 2}

noncomputable def opening (p Y : Bi) (z : FundingShapes.Bi) (i j : Fin 2) :=
  SixClass.opening p Y (double z) ++ [leaves z i j]

noncomputable def value (A : Game) (p Y : Bi) (z : FundingShapes.Bi) (i j : Fin 2) :=
  peak 8 (permit A p Y z i j)

noncomputable def triple (A : Game) (p Y : Bi) (z : FundingShapes.Bi) :=
  max (value A p Y z 0 0) (max (value A p Y z 0 1) (value A p Y z 1 1))

noncomputable def best (A : Game) :=
  max (triple A F chain5 (M 2)) (triple A L stars5 blocker)

private theorem six (A : Game) (p Y Z : Bi) (T : Bi) :
    MustPlay.remaining A (SixClass.opening p Y Z) T ↔ SixClass.allowed A p Y Z T := by
  simp only [MustPlay.remaining,SixClass.opening,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,SixClass.allowed,Fifth.allowed,Opening.after,ProfileTrees.E,Small.E]
  tauto

theorem ready (h : Row p Y z) (i j : Fin 2) : Prefix.Ready (opening p Y z i j) := by
  obtain ⟨legal,size⟩ := Seven.valid h i j
  exact (SixClass.ready h (.inl rfl)).snoc ((six ..).mpr legal) size.le

theorem remaining (A : Game) (p Y : Bi) (z : FundingShapes.Bi) (i j : Fin 2) :
    MustPlay.remaining A (opening p Y z i j) = permit A p Y z i j := by
  funext T
  apply propext
  rw [opening,Prefix.remainingSnoc,six]
  rfl

theorem clock (A : Game) (p Y : Bi) (z : FundingShapes.Bi) (i j : Fin 2) :
    Prefix.clock (opening p Y z i j) A = 8 + value A p Y z i j := by
  rw [Prefix.clock,remaining]
  rfl

private theorem pairs (ord : i ≤ j) :
    (i=0 ∧ j=0) ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=1) :=
  (by decide : ∀ a b : Fin 2, a ≤ b →
    (a=0 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=1)) i j ord

theorem leTriple (A : Game) (p Y : Bi) (z : FundingShapes.Bi) (ord : i ≤ j) :
    value A p Y z i j ≤ triple A p Y z := by
  unfold triple
  rcases pairs ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem leBest (A : Game) (h : Row p Y z) (ord : i ≤ j) :
    value A p Y z i j ≤ best A := by
  refine Nat.le_trans (leTriple _ _ _ _ ord) ?_
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact Nat.le_max_left _ _
  exact Nat.le_max_right _ _

theorem cap {A : Game} (h : Row p Y z) (inc : ∀ T, hit T → A T) (i j : Fin 2) :
    1 + value A p Y z i j ≤ SixClass.value A p Y (double z) := by
  obtain ⟨legal,size⟩ := Seven.valid h i j
  obtain ⟨xs,good,all,len⟩ := (peakSpec 8 (permit A p Y z i j)).1
  have play : TreeLegal 7 (leaves z i j::xs) :=
    ⟨size.le,fun _ k => (all _ k).2,good⟩
  have lim := (peakSpec 7 (SixClass.allowed A p Y (double z))).2 _ play (by
    intro T k
    rcases List.mem_cons.mp k with rfl|k
    · exact ⟨⟨⟨⟨inc _ legal.1.1.1.1,legal.1.1.1.2⟩,legal.1.1.2⟩,legal.1.2⟩,legal.2⟩
    exact (all _ k).1)
  rw [List.length_cons,len] at lim
  rw [Nat.add_comm]
  exact lim

theorem tripleCap {A : Game} (h : Row p Y z) (inc : ∀ T, hit T → A T) :
    1 + triple A p Y z ≤ SixClass.value A p Y (double z) := by
  have a := cap h inc 0 0
  have b := cap h inc 0 1
  have c := cap h inc 1 1
  unfold triple
  omega

/-- The colour game splits into an exact maximum of three lengths
even when this branch does not attain the global optimum. -/
theorem split (h : Row p Y z) :
    SixClass.value hit p Y (double z) = 1 + triple hit p Y z := by
  obtain ⟨xs,a,b,c⟩ := (peakSpec 7 (SixClass.allowed hit p Y (double z))).1
  obtain ⟨X,tail,i,j,rfl,ord,_,_,rest⟩ := Seven.seventh h ⟨a,b,c⟩
  change (X::tail).length = SixClass.value hit p Y (double z) at c
  have len : tail.length = value hit p Y z i j := rest.2.2
  have lo := leTriple hit p Y z ord
  have hi := tripleCap h (fun _ a => a)
  rw [List.length_cons] at c
  omega

theorem colour : W 0 = 8 + best hit := by
  rw [SixClass.colour,split chains,split stars,best]
  omega

def Wins (p Y : Bi) (z : FundingShapes.Bi) (i j : Fin 2) :=
  value hit p Y z i j = best hit

theorem allIff (h : Row p Y z) (i j : Fin 2) :
    (W 0 = 8 + value hit p Y z i j ↔ Wins p Y z i j) ∧
    (v 0 = 8 + value (wide 0) p Y z i j ↔ Wins p Y z i j) ∧
    (TREEn.u 0 = 8 + value (Front.allow 0) p Y z i j ↔ Wins p Y z i j) ∧
    (TREEn.w 0 = 8 + value (Collapse.external 0) p Y z i j ↔ Wins p Y z i j) ∧
    (TREE 3 = 7 + value anyTree p Y z i j ↔ Wins p Y z i j) := by
  have first : W 0 = 8 + value hit p Y z i j ↔ Wins p Y z i j := by
    rw [colour,Wins]
    omega
  have a := Prefix.iff (ready h i j)
  simp only [clock,first] at a
  exact ⟨first,a.1,a.2.1,a.2.2.1,Iff.trans (by omega) a.2.2.2⟩

theorem winsIff (h : Row p Y z) (ord : i ≤ j) :
    Wins p Y z i j ↔
      DFour.Wins p ∧ value hit p Y z i j = triple hit p Y z := by
  have le := leTriple hit p Y z ord
  have bound := Prefix.capColour (SixClass.ready h (.inl rfl))
  rw [SixClass.clock,split h] at bound
  rw [←(allIff h i j).1,←SixClass.wins h,split h]
  omega

/-- One sorted choice attains all five endpoints. -/
theorem joint :
    ∃ p Y z i j, Row p Y z ∧ i≤j ∧ Wins p Y z i j ∧
      W 0 = 8 + value hit p Y z i j ∧ v 0 = 8 + value (wide 0) p Y z i j ∧
      TREEn.u 0 = 8 + value (Front.allow 0) p Y z i j ∧
      TREEn.w 0 = 8 + value (Collapse.external 0) p Y z i j ∧
      TREE 3 = 7 + value anyTree p Y z i j := by
  obtain ⟨p,Y,z,h,_,eq,_⟩ := SixClass.joint
  obtain ⟨xs,a,b,c⟩ := (peakSpec 7 (SixClass.allowed hit p Y (double z))).1
  obtain ⟨X,tail,i,j,rfl,ord,_,_,rest⟩ := Seven.seventh h ⟨a,b,c⟩
  change (X::tail).length = SixClass.value hit p Y (double z) at c
  have len : tail.length = value hit p Y z i j := rest.2.2
  rw [List.length_cons] at c
  have e : W 0 = 8 + value hit p Y z i j := by omega
  obtain ⟨col,wide,front,height,tree⟩ := allIff h i j
  have w := col.mp e
  exact ⟨_,_,_,_,_,h,ord,w,e,wide.mpr w,front.mpr w,height.mpr w,tree.mpr w⟩

private theorem maxClock {A : Game} {n t : Nat}
    (h : Row p Y z) (ord : i ≤ j) (atMax : t = n + value A p Y z i j)
    (caps : ∀ p Y z, Row p Y z → ∀ i j, n + value A p Y z i j ≤ t) :
    t = n + best A := by
  have lower := leBest A h ord
  have hi (p Y : Bi) (z : FundingShapes.Bi) (h : Row p Y z) :
      n + triple A p Y z ≤ t := by
    have a := caps _ _ _ h 0 0
    have b := caps _ _ _ h 0 1
    have c := caps _ _ _ h 1 1
    unfold triple
    omega
  have a := hi _ _ _ chains
  have b := hi _ _ _ stars
  unfold best at lower ⊢
  omega

theorem endpoints :
    v 0 = 8 + best (wide 0) ∧
    TREEn.u 0 = 8 + best (Front.allow 0) ∧
    TREEn.w 0 = 8 + best (Collapse.external 0) ∧
    TREE 3 = 7 + best anyTree := by
  obtain ⟨p,Y,z,i,j,h,ord,_,_,a,b,c,d⟩ := joint
  refine ⟨maxClock h ord a ?_,maxClock h ord b ?_,maxClock h ord c ?_,maxClock h ord d ?_⟩
  · intro p Y z r i j
    exact (clock _ _ _ _ _ _) ▸ Prefix.capWide (ready r i j)
  · intro p Y z r i j
    exact (clock _ _ _ _ _ _) ▸ Prefix.capFront (ready r i j)
  · intro p Y z r i j
    exact (clock _ _ _ _ _ _) ▸ Prefix.capHeight (ready r i j)
  intro p Y z r i j
  have le := Prefix.capTree (ready r i j)
  rw [clock] at le
  omega

theorem tree :
    TREE 3 = 7 + max (triple anyTree F chain5 (M 2))
      (triple anyTree L stars5 blocker) := endpoints.2.2.2

/-- This compares ties for first place as well as unique victories.
It does not assert that losing choices occur in the same order. -/
theorem sameWinners (h : Row p Y z) (i j : Fin 2) :
    (value (wide 0) p Y z i j = best (wide 0) ↔ Wins p Y z i j) ∧
    (value (Front.allow 0) p Y z i j = best (Front.allow 0) ↔ Wins p Y z i j) ∧
    (value (Collapse.external 0) p Y z i j = best (Collapse.external 0) ↔ Wins p Y z i j) ∧
    (value anyTree p Y z i j = best anyTree ↔ Wins p Y z i j) := by
  obtain ⟨_,a,b,c,d⟩ := allIff h i j
  obtain ⟨va,vb,vc,vd⟩ := endpoints
  exact ⟨Iff.trans (by omega) a,Iff.trans (by omega) b,Iff.trans (by omega) c,
    Iff.trans (by omega) d⟩

/-- An arbitrary completion, with the singleton colour chosen freely.
The two remaining colours are included in their usual order. -/
noncomputable def play (c : Fin 3) (p Y : Bi) (z : FundingShapes.Bi) (i j : Fin 2)
    (tail : List Bi) :=
  ColourOpening.single c :: (opening p Y z i j ++ tail).map (OpeningEquivalence.includeTree c)

private theorem unmap {n : Nat} {c : Fin 3} {xs : List Bi}
    (ok : TreeLegal n (xs.map (OpeningEquivalence.includeTree c))) : TreeLegal n xs := by
  induction xs generalizing n with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨ok.1,fun y m f => ok.2.1 _ (List.mem_map_of_mem m)
      ((OpeningEquivalence.includeOrder c x y).mpr f),ih ok.2.2⟩

/-- Every optimal unrestricted suffix after a winning opening produces
an actual optimum. Conversely, an optimal play with this opening must
use a winning choice and a longest suffix. -/
theorem completionIff (h : Row p Y z) (i j : Fin 2) (c : Fin 3) (tail : List Bi) :
    TreeLegal 1 (play c p Y z i j tail) ∧ (play c p Y z i j tail).length = TREE 3 ↔
      Wins p Y z i j ∧ Phase.Best 8 (permit anyTree p Y z i j) tail := by
  have sz : (opening p Y z i j).length = 6 := rfl
  have iff_ := (allIff h i j).2.2.2.2
  simp only [play,List.length_cons,List.length_map,List.length_append,sz]
  constructor
  · rintro ⟨ok,len⟩
    have init : TreeLegal 2 (opening p Y z i j ++ tail) := unmap ok.2.2
    have best_ : Phase.Best 2 anyTree (opening p Y z i j ++ tail) := by
      refine ⟨init,fun _ _ => trivial,?_⟩
      rw [FriedmanOrderBridge.TREE_eq_native,OpeningEquivalence.exactOpening 2] at len
      rw [List.length_append,sz]
      change 6 + tail.length + 1 = 1 + peak 2 anyTree at len
      omega
    have last := MustPlay.suffix best_
    rw [remaining,sz] at last
    have eq : tail.length = value anyTree p Y z i j := last.2.2
    exact ⟨iff_.mp (by omega),last⟩
  rintro ⟨win,suffix⟩
  have eq : tail.length = value anyTree p Y z i j := suffix.2.2
  have end_ := iff_.mpr win
  refine ⟨(OpeningEquivalence.firstColour c _).mpr ⟨_,?_,rfl⟩,by omega⟩
  rw [←remaining] at suffix
  exact DecimalExchange.join (ready h i j).legal suffix.1
    (fun x m y n => (suffix.2.1 y n).2 x m)

theorem attained (h : Row p Y z) (i j : Fin 2) (c : Fin 3) :
    Wins p Y z i j ↔ ∃ tail, TreeLegal 1 (play c p Y z i j tail) ∧
      (play c p Y z i j tail).length = TREE 3 := by
  constructor
  · intro win
    obtain ⟨xs,a,b,d⟩ := (peakSpec 8 (permit anyTree p Y z i j)).1
    exact ⟨xs,(completionIff h i j c xs).mpr ⟨win,a,b,d⟩⟩
  rintro ⟨xs,a⟩
  exact ((completionIff h i j c xs).mp a).1

/-- The choice read off a normalized optimum is itself a winner.
All six opening terms may have noncanonical vertex numberings. -/
theorem forced {xs : List Bi} (start : Seven.Starts xs) (time : 2 + xs.length = W 0) :
    ∃ x y a b c d tail p Y z i j, xs = x::y::a::b::c::d::tail ∧
      (E x OpeningHC.D.1 ∧ E OpeningHC.D.1 x) ∧ (E y OpeningHC.D.2 ∧ E OpeningHC.D.2 y) ∧
      Row p Y z ∧ Wins p Y z i j ∧ (E a p ∧ E p a) ∧
      (E b Y ∧ E Y b) ∧ (E c (double z) ∧ E (double z) c) ∧
      i ≤ j ∧ (E d (leaves z i j) ∧ E (leaves z i j) d) ∧
      Phase.Best 8 (permit hit p Y z i j) tail := by
  obtain ⟨x,y,a,b,c,d,tail,p,Y,z,i,j,rfl,hx,hy,r,_,ha,hb,hc,ord,hd,last⟩ := start
  have len : tail.length = value hit p Y z i j := last.2.2
  simp only [List.length_cons] at time
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,hx,hy,r,(allIff r i j).1.mp (by omega),
    ha,hb,hc,ord,hd,last⟩

#print axioms forced
#print axioms completionIff
#print axioms attained
#print axioms endpoints
#print axioms tree
#print axioms sameWinners
#print axioms split
#print axioms colour
#print axioms allIff
#print axioms winsIff
#print axioms joint
end TreeThree.SevenClocks
