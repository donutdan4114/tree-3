import TreeThree.Ninth

/-! The two canonical histories through turn nine have the same
winning criterion at each endpoint. Attainment is stated for actual
plays with any choice of the initial singleton colour. -/
namespace TreeThree.NineClocks
open TreeResearch GlobalExchange
open Small (Bi E hit)
open FundingShapes (unary B)
open DGoal (F L)
open Fifth (chain5 stars5)
open Nine (choice permit)
open MultiOrder (W)
open Opening (Game)
open OpeningLift (wide anyTree)
open BinarySplit (v)
open FriedmanOrderBridge (TREE)
open SixClass

variable {p Y : Bi} {w : FundingShapes.Bi}

theorem chains : Shift.Order F chain5 (DPrelude.green 2) := EightClocks.chains
theorem stars : Shift.Order L stars5 T5.forkTop := EightClocks.stars

noncomputable def opening (p Y : Bi) (w : FundingShapes.Bi) :=
  EightClocks.opening p Y w .bgg ++ [choice (unary B w) .twin]

noncomputable def value (A : Game) (p Y : Bi) (w : FundingShapes.Bi) :=
  peak 10 (permit A p Y w .twin)

noncomputable def left (A : Game) := value A F chain5 (DPrelude.green 2)
noncomputable def right (A : Game) := value A L stars5 T5.forkTop
noncomputable def best (A : Game) := max (left A) (right A)

def Wins (p Y : Bi) (w : FundingShapes.Bi) := value hit p Y w = best hit

theorem ready (r : Shift.Order p Y w) : Prefix.Ready (opening p Y w) := by
  apply (EightClocks.ready r EightClocks.full).snoc _ (NineCover.size r.payload.size .twin).le
  rw [EightClocks.remaining]
  exact NineCover.valid r .twin

theorem remaining (A : Game) (p Y : Bi) (w : FundingShapes.Bi) :
    MustPlay.remaining A (opening p Y w) = permit A p Y w .twin := by
  funext T
  apply propext
  rw [opening,Prefix.remainingSnoc,EightClocks.remaining]
  rfl

theorem clock (A : Game) (p Y : Bi) (w : FundingShapes.Bi) :
    Prefix.clock (opening p Y w) A = 10 + value A p Y w := by
  rw [Prefix.clock,remaining]
  rfl

theorem split (r : Shift.Order p Y w) :
    EightClocks.value hit p Y w .bgg = 1 + value hit p Y w := by
  obtain ⟨xs,a,b,c⟩ := (peakSpec 9 (Nine.Allowed p Y w)).1
  obtain ⟨T,tail,rfl,_,_,rest⟩ := Nine.ninth r ⟨a,b,c⟩
  change (T::tail).length = EightClocks.value hit p Y w .bgg at c
  have len : tail.length = value hit p Y w := rest.2.2
  rw [List.length_cons] at c
  omega

theorem colour : W 0 = 10 + best hit := by
  have a : W 0 = 9 + max
      (EightClocks.value hit F chain5 (DPrelude.green 2) .bgg)
      (EightClocks.value hit L stars5 T5.forkTop .bgg) := EightFinal.endpoints.1
  rw [split chains,split stars] at a
  unfold best left right
  omega

theorem allIff (r : Shift.Order p Y w) :
    (W 0 = 10 + value hit p Y w ↔ Wins p Y w) ∧
    (v 0 = 10 + value (wide 0) p Y w ↔ Wins p Y w) ∧
    (TREEn.u 0 = 10 + value (Front.allow 0) p Y w ↔ Wins p Y w) ∧
    (TREEn.w 0 = 10 + value (Collapse.external 0) p Y w ↔ Wins p Y w) ∧
    (TREE 3 = 9 + value anyTree p Y w ↔ Wins p Y w) := by
  have first : W 0 = 10 + value hit p Y w ↔ Wins p Y w := by
    rw [colour,Wins]
    omega
  have a := Prefix.iff (ready r)
  simp only [clock,first] at a
  exact ⟨first,a.1,a.2.1,a.2.2.1,Iff.trans (by omega) a.2.2.2⟩

theorem wins (r : Shift.Order p Y w) : Wins p Y w ↔ DFour.Wins p := by
  rw [← (allIff r).1,← EightClocks.wins EightFinal.single r,
    ← (EightFinal.allIff r EightClocks.full).1,split r]
  omega

private theorem maxClock {A : Game} {n t : Nat}
    (l : n + left A ≤ t) (r : n + right A ≤ t)
    (a : t = n + left A ↔ left hit = best hit)
    (b : t = n + right A ↔ right hit = best hit) :
    t = n + best A := by
  unfold best at *
  omega

theorem endpoints :
    W 0 = 10 + best hit ∧
    v 0 = 10 + best (wide 0) ∧
    TREEn.u 0 = 10 + best (Front.allow 0) ∧
    TREEn.w 0 = 10 + best (Collapse.external 0) ∧
    TREE 3 = 9 + best anyTree := by
  obtain ⟨_,a,b,c,d⟩ := allIff chains
  obtain ⟨_,e,f,g,k⟩ := allIff stars
  have ca := ready chains
  have cb := ready stars
  refine ⟨colour,maxClock ?_ ?_ a e,maxClock ?_ ?_ b f,maxClock ?_ ?_ c g,maxClock ?_ ?_ d k⟩
  · exact (clock ..) ▸ Prefix.capWide ca
  · exact (clock ..) ▸ Prefix.capWide cb
  · exact (clock ..) ▸ Prefix.capFront ca
  · exact (clock ..) ▸ Prefix.capFront cb
  · exact (clock ..) ▸ Prefix.capHeight ca
  · exact (clock ..) ▸ Prefix.capHeight cb
  · have le := Prefix.capTree ca
    rw [clock] at le
    unfold left
    omega
  have le := Prefix.capTree cb
  rw [clock] at le
  unfold right
  omega

theorem tree : TREE 3 = 9 + best anyTree := (endpoints).2.2.2.2

theorem sameWinners (r : Shift.Order p Y w) :
    (value (wide 0) p Y w = best (wide 0) ↔ Wins p Y w) ∧
    (value (Front.allow 0) p Y w = best (Front.allow 0) ↔ Wins p Y w) ∧
    (value (Collapse.external 0) p Y w = best (Collapse.external 0) ↔ Wins p Y w) ∧
    (value anyTree p Y w = best anyTree ↔ Wins p Y w) := by
  obtain ⟨_,a,b,c,d⟩ := allIff r
  obtain ⟨_,va,vb,vc,vd⟩ := endpoints
  exact ⟨Iff.trans (by omega) a,Iff.trans (by omega) b,Iff.trans (by omega) c,
    Iff.trans (by omega) d⟩

theorem compare :
    (left hit ≤ right hit ↔ left anyTree ≤ right anyTree) ∧
    (right hit ≤ left hit ↔ right anyTree ≤ left anyTree) := by
  have a : left anyTree = best anyTree ↔ left hit = best hit := (sameWinners chains).2.2.2
  have b : right anyTree = best anyTree ↔ right hit = best hit := (sameWinners stars).2.2.2
  unfold best at a b
  omega

theorem tie : left hit = right hit ↔ left anyTree = right anyTree := by
  obtain ⟨a,b⟩ := compare
  omega

noncomputable def play (c : Fin 3) (p Y : Bi) (w : FundingShapes.Bi)
    (tail : List Small.Bi) :=
  ColourOpening.single c :: (opening p Y w ++ tail).map (OpeningEquivalence.includeTree c)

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
theorem completionIff (r : Shift.Order p Y w) (c : Fin 3) (tail : List Small.Bi) :
    TreeLegal 1 (play c p Y w tail) ∧ (play c p Y w tail).length = TREE 3 ↔
      Wins p Y w ∧ Phase.Best 10 (permit anyTree p Y w .twin) tail := by
  have sz : (opening p Y w).length = 8 := rfl
  have iff_ := (allIff r).2.2.2.2
  simp only [play,List.length_cons,List.length_map,List.length_append,sz]
  constructor
  · rintro ⟨ok,len⟩
    have init : TreeLegal 2 (opening p Y w ++ tail) := unmap ok.2.2
    have best_ : Phase.Best 2 anyTree (opening p Y w ++ tail) := by
      refine ⟨init,fun _ _ => trivial,?_⟩
      rw [FriedmanOrderBridge.TREE_eq_native,OpeningEquivalence.exactOpening 2] at len
      rw [List.length_append,sz]
      change 8 + tail.length + 1 = 1 + peak 2 anyTree at len
      omega
    have last := MustPlay.suffix best_
    rw [remaining,sz] at last
    have eq : tail.length = value anyTree p Y w := last.2.2
    exact ⟨iff_.mp (by omega),last⟩
  rintro ⟨win,suffix⟩
  have eq : tail.length = value anyTree p Y w := suffix.2.2
  have end_ := iff_.mpr win
  refine ⟨(OpeningEquivalence.firstColour c _).mpr ⟨_,?_,rfl⟩,by omega⟩
  rw [←remaining] at suffix
  exact DecimalExchange.join (ready r).legal suffix.1
    (fun x m y n => (suffix.2.1 y n).2 x m)

theorem attained (r : Shift.Order p Y w) (c : Fin 3) :
    Wins p Y w ↔ ∃ tail, TreeLegal 1 (play c p Y w tail) ∧
      (play c p Y w tail).length = TREE 3 := by
  constructor
  · intro win
    obtain ⟨xs,a,b,d⟩ := (peakSpec 10 (permit anyTree p Y w .twin)).1
    exact ⟨xs,(completionIff r c xs).mpr ⟨win,a,b,d⟩⟩
  rintro ⟨xs,a⟩
  exact ((completionIff r c xs).mp a).1

theorem realized (r : Shift.Order p Y w) (c : Fin 3) :
    DFour.Wins p ↔ ∃ tail, TreeLegal 1 (play c p Y w tail) ∧
      (play c p Y w tail).length = TREE 3 :=
  (wins r).symm.trans (attained r c)

#print axioms split
#print axioms wins
#print axioms endpoints
#print axioms allIff
#print axioms tie
#print axioms realized
end TreeThree.NineClocks
