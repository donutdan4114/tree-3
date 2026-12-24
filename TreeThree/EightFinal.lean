import TreeThree.EightChain
import TreeThree.EightFour
import TreeThree.EightClocks

/-! In either row the eighth tree is the green root with the unused
four-node tag, one blue leaf and two green leaves. -/
namespace TreeThree.EightFinal
open TreeResearch GlobalExchange
open FundingShapes (Bi unary B)
open NativeBranches (real)
open Small (E hit)
open OpeningHC (D)
open Opening (Game)
open Seven (leaves)
open SixClass (double)
open Phase (Best Divided)
open MultiOrder (Only paint)
open ShiftReplay (Moves)
open EightCover (Candidate)
open FriedmanOrderBridge (TREE)

open Eight (choice permit Full)
open EightClocks (value best left right Wins opening ready remaining)
open MultiOrder (W)
open OpeningLift (wide anyTree)
open BinarySplit (v)

variable {p Y T : Small.Bi} {w : Bi} {xs : List Small.Bi} {u : Candidate}

theorem single : EightClocks.SingleOnly := by
  intro p Y w xs r opt
  obtain ⟨T,tail,u,rfl,_,h,e,f,best⟩ := Eight.eighth r opt
  cases u with
  | gg => exact (h.1 rfl).elim
  | bg => exact (h.2 rfl).elim
  | ggg => exact (EightGreen.skip r opt e).elim
  | bgg => exact ⟨T,tail,rfl,e,f,best⟩
  | b_gg => exact (EightChain.skip r opt e).elim
  | gb_g => exact (EightFour.skip r (.inl rfl) opt e).elim
  | bg_g => exact (EightFour.skip r (.inr (.inl rfl)) opt e).elim
  | gg_g => exact (EightFour.skip r (.inr (.inr rfl)) opt e).elim

def Starts (xs : List Small.Bi) :=
  ∃ x y a b c d T tail p Y w, xs=x::y::a::b::c::d::T::tail ∧
    (E x D.1 ∧ E D.1 x) ∧ (E y D.2 ∧ E D.2 y) ∧
    Shift.Order p Y w ∧ DFour.Wins p ∧ (E a p ∧ E p a) ∧ (E b Y ∧ E Y b) ∧
    (E c (double (unary B w)) ∧ E (double (unary B w)) c) ∧
    (E d (leaves (unary B w) 0 0) ∧ E (leaves (unary B w) 0 0) d) ∧
    T.n = 8 ∧ (E T (choice (unary B w) .bgg) ∧ E (choice (unary B w) .bgg) T) ∧
    Best 9 (permit hit p Y w .bgg) tail

theorem forced (h : BlueOnly.Starts xs) : Starts xs := by
  obtain ⟨x,y,a,b,c,d,ys,p,Y,z,rfl,hx,hy,order,win,ea,eb,ec,ed,opt⟩ := h
  obtain ⟨w,rfl,r⟩ := Eight.row order
  obtain ⟨T,tail,rfl,e,f,best⟩ := single r opt
  have sz := Nat.le_antisymm (ProfileTrees.mono e) (ProfileTrees.mono f)
  rw [Eight.size r.payload _ EightClocks.full] at sz
  exact ⟨x,y,a,b,c,d,T,tail,p,Y,w,rfl,hx,hy,r,win,ea,eb,ec,ed,sz,⟨e,f⟩,best⟩

theorem three {xs : List (Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (first : Tree 3) (d : Fin 3) (ys : List Small.Bi) (a : Fin 2)
      (p : List Small.Bi) (tail : List (Tree 1)),
      xs = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = p ++ tail.map (MultiOrder.mono 1) ∧
      Starts p ∧ Divided 0 p tail := by
  obtain ⟨first,d,ys,a,p,tail,eq,size,pure,v,start,div⟩ := Seventh.three legal opt
  exact ⟨first,d,ys,a,p,tail,eq,size,pure,v,forced start,div⟩

theorem margin (r : Shift.Order p Y w) (hu : Full u) (ne : u ≠ .bgg) :
    (if u = .ggg ∨ u = .b_gg then 1 else 4) + value hit p Y w u ≤
      value hit p Y w .bgg := by
  split
  next h =>
    rcases h with rfl|rfl
    · exact EightGreen.improve r
    exact EightChain.improve r
  next h =>
    have k : EightFour.Tested u := by
      cases u <;> simp_all [Full,EightFour.Tested]
    have cap : 5 + value hit p Y w u ≤ SevenClocks.value hit p Y (unary B w) 0 0 :=
      EightFour.margin r k
    rw [EightClocks.split single r] at cap
    omega

theorem endpoints :
    W 0 = 9 + best hit ∧
    v 0 = 9 + best (wide 0) ∧
    TREEn.u 0 = 9 + best (Front.allow 0) ∧
    TREEn.w 0 = 9 + best (Collapse.external 0) ∧
    TREE 3 = 8 + best anyTree :=
  EightClocks.endpoints single

theorem tree : TREE 3 = 8 + best anyTree :=
  EightClocks.tree single

theorem compare :
    (left hit ≤ right hit ↔ left anyTree ≤ right anyTree) ∧
    (right hit ≤ left hit ↔ right anyTree ≤ left anyTree) :=
  EightClocks.compare single

theorem tie : left hit = right hit ↔ left anyTree = right anyTree :=
  EightClocks.tie single

theorem allIff (r : Shift.Order p Y w) (hu : Full u) :
    (W 0 = 9 + value hit p Y w u ↔ Wins p Y w u) ∧
    (v 0 = 9 + value (wide 0) p Y w u ↔ Wins p Y w u) ∧
    (TREEn.u 0 = 9 + value (Front.allow 0) p Y w u ↔ Wins p Y w u) ∧
    (TREEn.w 0 = 9 + value (Collapse.external 0) p Y w u ↔ Wins p Y w u) ∧
    (TREE 3 = 8 + value anyTree p Y w u ↔ Wins p Y w u) :=
  EightClocks.allIff single r hu

theorem winsIff (r : Shift.Order p Y w) (hu : Full u) :
    Wins p Y w u ↔ u = .bgg ∧ DFour.Wins p :=
  EightClocks.winsIff single r hu

theorem strict (r : Shift.Order p Y w) (hu : Full u)
    (ne : u ≠ .bgg) :
    9 + value hit p Y w u < W 0 ∧
    9 + value (wide 0) p Y w u < v 0 ∧
    9 + value (Front.allow 0) p Y w u < TREEn.u 0 ∧
    9 + value (Collapse.external 0) p Y w u < TREEn.w 0 ∧
    8 + value anyTree p Y w u < TREE 3 :=
  EightClocks.strict single r hu ne

noncomputable def play (c : Fin 3) (p Y : Small.Bi) (w : Bi) (u : Candidate)
    (tail : List Small.Bi) :=
  ColourOpening.single c :: (opening p Y w u ++ tail).map (OpeningEquivalence.includeTree c)

private theorem unmap {n : Nat} {c : Fin 3} {xs : List Small.Bi}
    (ok : TreeLegal n (xs.map (OpeningEquivalence.includeTree c))) : TreeLegal n xs := by
  induction xs generalizing n with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨ok.1,fun y m f => ok.2.1 _ (List.mem_map_of_mem m)
      ((OpeningEquivalence.includeOrder c x y).mpr f),ih ok.2.2⟩

/-- Every optimal unrestricted suffix after a winning opening produces
an actual optimum. Conversely, an optimal play with this opening must
use a winning choice and a longest suffix. -/
theorem completionIff (r : Shift.Order p Y w) (hu : Full u) (c : Fin 3) (tail : List Small.Bi) :
    TreeLegal 1 (play c p Y w u tail) ∧ (play c p Y w u tail).length = TREE 3 ↔
      Wins p Y w u ∧ Phase.Best 9 (permit anyTree p Y w u) tail := by
  have sz : (opening p Y w u).length = 7 := rfl
  have iff_ := (allIff r hu).2.2.2.2
  simp only [play,List.length_cons,List.length_map,List.length_append,sz]
  constructor
  · rintro ⟨ok,len⟩
    have init : TreeLegal 2 (opening p Y w u ++ tail) := unmap ok.2.2
    have best_ : Phase.Best 2 anyTree (opening p Y w u ++ tail) := by
      refine ⟨init,fun _ _ => trivial,?_⟩
      rw [FriedmanOrderBridge.TREE_eq_native,OpeningEquivalence.exactOpening 2] at len
      rw [List.length_append,sz]
      change 7 + tail.length + 1 = 1 + peak 2 anyTree at len
      omega
    have last := MustPlay.suffix best_
    rw [remaining,sz] at last
    have eq : tail.length = value anyTree p Y w u := last.2.2
    exact ⟨iff_.mp (by omega),last⟩
  rintro ⟨win,suffix⟩
  have eq : tail.length = value anyTree p Y w u := suffix.2.2
  have end_ := iff_.mpr win
  refine ⟨(OpeningEquivalence.firstColour c _).mpr ⟨_,?_,rfl⟩,by omega⟩
  rw [←remaining] at suffix
  exact DecimalExchange.join (ready r hu).legal suffix.1
    (fun x m y n => (suffix.2.1 y n).2 x m)

theorem attained (r : Shift.Order p Y w) (hu : Full u) (c : Fin 3) :
    Wins p Y w u ↔ ∃ tail, TreeLegal 1 (play c p Y w u tail) ∧
      (play c p Y w u tail).length = TREE 3 := by
  constructor
  · intro win
    obtain ⟨xs,a,b,d⟩ := (peakSpec 9 (permit anyTree p Y w u)).1
    exact ⟨xs,(completionIff r hu c xs).mpr ⟨win,a,b,d⟩⟩
  rintro ⟨xs,a⟩
  exact ((completionIff r hu c xs).mp a).1

theorem realized (r : Shift.Order p Y w) (c : Fin 3) :
    DFour.Wins p ↔ ∃ tail, TreeLegal 1 (play c p Y w .bgg tail) ∧
      (play c p Y w .bgg tail).length = TREE 3 :=
  (EightClocks.wins single r).symm.trans (attained r EightClocks.full c)

#print axioms single
#print axioms three
#print axioms endpoints
#print axioms realized
end TreeThree.EightFinal
