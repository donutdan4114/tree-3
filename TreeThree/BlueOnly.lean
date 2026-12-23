import TreeThree.SevenClocks

/-! Consequences of strict losses for both choices containing a green
leaf. All comparisons take the two quantitative gaps as a hypothesis. -/
namespace TreeThree.BlueOnly
open TreeResearch
open Small (Bi E hit)
open SevenClocks (value triple best Wins play)
open DGoal (F L)
open EJPrelude (M blocker)
open Fifth (chain5 stars5)
open SixClass (Row double chains stars)
open Seven (leaves permit)
open MultiOrder (W Only paint)
open Opening (Game)
open OpeningLift (wide anyTree)
open OpeningHC (D)
open BinarySplit (v)
open Phase (Best Divided)
open FriedmanOrderBridge (TREE)

def Gaps := ∀ {p Y : Bi} {z : FundingShapes.Bi}, Row p Y z →
  5 + value hit p Y z 0 1 ≤ triple hit p Y z ∧
  2 + value hit p Y z 1 1 ≤ triple hit p Y z

variable {p Y : Bi} {z : FundingShapes.Bi} {i j : Fin 2} {xs : List Bi}

theorem blue (gaps : Gaps) (h : Row p Y z) : triple hit p Y z = value hit p Y z 0 0 := by
  obtain ⟨a,b⟩ := gaps h
  unfold triple at *
  omega

theorem unique (gaps : Gaps) (h : Row p Y z) (ord : i ≤ j)
    (eq : value hit p Y z i j = triple hit p Y z) : i = 0 ∧ j = 0 := by
  obtain ⟨a,b⟩ := gaps h
  rcases EJPrelude.twoCases j with rfl|rfl
  · exact ⟨Fin.ext (by omega),rfl⟩
  rcases EJPrelude.twoCases i with rfl|rfl <;> omega

/-- Within either branch, including one that loses on turn four. -/
theorem split (gaps : Gaps) (h : Row p Y z) :
    SixClass.value hit p Y (double z) = 1 + value hit p Y z 0 0 := by
  rw [SevenClocks.split h,blue gaps h]

theorem exactResidual (gaps : Gaps) (h : Row p Y z) :
    DFour.residual p = 3 + value hit p Y z 0 0 := by
  rw [Fifth.exactResidual h.follow,SixClass.residual h,split gaps h]
  omega

theorem seventh (gaps : Gaps) (h : Row p Y z)
    (opt : Best 7 (SixClass.allowed hit p Y (double z)) xs) :
    ∃ X tail, xs = X::tail ∧ E X (leaves z 0 0) ∧ E (leaves z 0 0) X ∧
      Best 8 (permit hit p Y z 0 0) tail := by
  obtain ⟨X,tail,i,j,rfl,ord,f,g,last⟩ := Seven.seventh h opt
  have a : (X::tail).length = SixClass.value hit p Y (double z) := opt.2.2
  have b : tail.length = value hit p Y z i j := last.2.2
  rw [List.length_cons,SevenClocks.split h] at a
  obtain ⟨rfl,rfl⟩ := unique gaps h ord (by omega)
  exact ⟨_,_,rfl,f,g,last⟩

def Starts (xs : List Bi) :=
  ∃ x y a b c d tail p Y z, xs=x::y::a::b::c::d::tail ∧
    (E x D.1 ∧ E D.1 x) ∧ (E y D.2 ∧ E D.2 y) ∧
    Row p Y z ∧ DFour.Wins p ∧ (E a p ∧ E p a) ∧
    (E b Y ∧ E Y b) ∧ (E c (double z) ∧ E (double z) c) ∧
    (E d (leaves z 0 0) ∧ E (leaves z 0 0) d) ∧
    Best 8 (permit hit p Y z 0 0) tail

theorem forced (gaps : Gaps) (h : SixClass.Starts xs) : Starts xs := by
  obtain ⟨x,y,a,b,c,rest,p,Y,z,rfl,hx,hy,r,w,u,v,s,opt⟩ := h
  obtain ⟨d,tail,rfl,f,g,last⟩ := seventh gaps r opt
  exact ⟨x,y,a,b,c,d,tail,p,Y,z,rfl,hx,hy,r,w,u,v,s,⟨f,g⟩,last⟩

theorem three (gaps : Gaps) {xs : List (Tree 3)} (legal : TreeLegal 1 xs)
    (opt : xs.length = TREE 3) :
    ∃ (first : Tree 3) (d : Fin 3) (ys : List Bi) (a : Fin 2)
      (p : List Bi) (rest : List (Tree 1)),
      xs = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = p ++ rest.map (MultiOrder.mono 1) ∧
      Starts p ∧ Divided 0 p rest := by
  obtain ⟨first,d,ys,a,p,rest,eq,size,pure,v,start,div⟩ := SixClass.three legal opt
  exact ⟨first,d,ys,a,p,rest,eq,size,pure,v,forced gaps start,div⟩

theorem wins (gaps : Gaps) (h : Row p Y z) : Wins p Y z 0 0 ↔ DFour.Wins p := by
  rw [SevenClocks.winsIff h (Nat.le_refl _ : (0 : Fin 2) ≤ 0),blue gaps h]
  exact ⟨fun a => a.1,fun a => ⟨a,rfl⟩⟩

theorem allIff (gaps : Gaps) (h : Row p Y z) :
    (W 0 = 8 + value hit p Y z 0 0 ↔ DFour.Wins p) ∧
    (v 0 = 8 + value (wide 0) p Y z 0 0 ↔ DFour.Wins p) ∧
    (TREEn.u 0 = 8 + value (Front.allow 0) p Y z 0 0 ↔ DFour.Wins p) ∧
    (TREEn.w 0 = 8 + value (Collapse.external 0) p Y z 0 0 ↔ DFour.Wins p) ∧
    (TREE 3 = 7 + value anyTree p Y z 0 0 ↔ DFour.Wins p) := by
  rw [←wins gaps h]
  exact SevenClocks.allIff h 0 0

theorem attained (gaps : Gaps) (h : Row p Y z) (c : Fin 3) :
    DFour.Wins p ↔ ∃ tail, TreeLegal 1 (play c p Y z 0 0 tail) ∧
      (play c p Y z 0 0 tail).length = TREE 3 :=
  (wins gaps h).symm.trans (SevenClocks.attained h 0 0 c)

noncomputable def left (A : Game) := value A F chain5 (M 2) 0 0
noncomputable def right (A : Game) := value A L stars5 blocker 0 0
noncomputable def two (A : Game) := max (left A) (right A)

private theorem reduce {A : Game} (h : Row p Y z) (eq : value A p Y z 0 0 = best A) :
    best A = two A := by
  have a := SevenClocks.leBest A chains (le_refl (0 : Fin 2))
  have b := SevenClocks.leBest A stars (le_refl (0 : Fin 2))
  unfold two left right
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

/-- The same two openings determine the unrestricted maximum and all
intermediate maxima. This makes no claim about a losing branch's
unrestricted optimum after its first six terms. -/
theorem endpoints (gaps : Gaps) :
    W 0 = 8 + two hit ∧
    v 0 = 8 + two (wide 0) ∧
    TREEn.u 0 = 8 + two (Front.allow 0) ∧
    TREEn.w 0 = 8 + two (Collapse.external 0) ∧
    TREE 3 = 7 + two anyTree := by
  obtain ⟨p,Y,z,r,w,_⟩ := SixClass.joint
  have win := (wins gaps r).mpr w
  obtain ⟨a,b,c,d⟩ := SevenClocks.sameWinners r 0 0
  rw [←reduce r (A:=hit) win,←reduce r (a.mpr win),←reduce r (b.mpr win),
    ←reduce r (c.mpr win),←reduce r (d.mpr win)]
  exact ⟨SevenClocks.colour,SevenClocks.endpoints⟩

theorem tree (gaps : Gaps) :
    TREE 3 = 7 + max (value anyTree F chain5 (M 2) 0 0)
      (value anyTree L stars5 blocker 0 0) := (endpoints gaps).2.2.2.2

/-- The two nonblue choices cannot attain the unrestricted maximum.
The numerical margins in Gaps are for the colour game alone. -/
theorem strict (gaps : Gaps) (h : Row p Y z) (i : Fin 2) :
    7 + value anyTree p Y z i 1 < TREE 3 := by
  have ord : i ≤ 1 := (by decide : ∀ i : Fin 2, i ≤ 1) i
  have cap := SevenClocks.leBest anyTree h ord
  have t := SevenClocks.endpoints.2.2.2
  apply Nat.lt_of_le_of_ne (by omega)
  intro eq
  have win := (SevenClocks.allIff h i 1).2.2.2.2.mp eq.symm
  have hi := ((SevenClocks.winsIff h ord).mp win).2
  exact absurd (unique gaps h ord hi).2 (by decide)

theorem compare (gaps : Gaps) :
    (left hit ≤ right hit ↔ left anyTree ≤ right anyTree) ∧
    (right hit ≤ left hit ↔ right anyTree ≤ left anyTree) := by
  have f : TREE 3 = 7 + left anyTree ↔ W 0 = 8 + left hit :=
    (allIff gaps chains).2.2.2.2.trans (allIff gaps chains).1.symm
  have l : TREE 3 = 7 + right anyTree ↔ W 0 = 8 + right hit :=
    (allIff gaps stars).2.2.2.2.trans (allIff gaps stars).1.symm
  have a : W 0 = 8 + max (left hit) (right hit) := (endpoints gaps).1
  have b : TREE 3 = 7 + max (left anyTree) (right anyTree) := tree gaps
  omega

theorem tie (gaps : Gaps) : left hit = right hit ↔ left anyTree = right anyTree := by
  have := compare gaps
  omega

#print axioms strict
#print axioms compare
#print axioms tie
#print axioms split
#print axioms exactResidual
#print axioms seventh
#print axioms three
#print axioms wins
#print axioms allIff
#print axioms attained
#print axioms endpoints
#print axioms tree
end TreeThree.BlueOnly
