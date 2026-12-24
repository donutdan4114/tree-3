import TreeThree.Eighth

/-! Conditional reduction of the five endpoints to two histories.
The only extra hypothesis concerns the single colour-bearing survivor
on turn eight. Winning histories are common to all five games. -/
namespace TreeThree.EightClocks
open TreeResearch GlobalExchange
open Small (Bi E hit)
open FundingShapes (unary B)
open DGoal (F L)
open Fifth (chain5 stars5)
open EightCover (Candidate)
open Eight (choice permit Full)
open ShiftReplay (Moves)
open MultiOrder (W)
open Opening (Game)
open OpeningLift (wide anyTree)
open BinarySplit (v)
open FriedmanOrderBridge (TREE)
open SixClass
open Phase (Best)

def SingleOnly := ∀ {p Y : Bi} {w : FundingShapes.Bi} {xs : List Bi},
  Shift.Order p Y w → Best 8 (Moves p Y w) xs →
  ∃ T tail, xs = T::tail ∧ E T (choice (unary B w) .bgg) ∧
    E (choice (unary B w) .bgg) T ∧ Best 9 (permit hit p Y w .bgg) tail

variable {p Y : Bi} {w : FundingShapes.Bi} {u : Candidate}

theorem full : Full .bgg := ⟨by decide,by decide⟩

theorem chains : Shift.Order F chain5 (DPrelude.green 2) := .inl ⟨rfl,rfl,rfl⟩
theorem stars : Shift.Order L stars5 T5.forkTop := .inr ⟨rfl,rfl,rfl⟩

noncomputable def opening (p Y : Bi) (w : FundingShapes.Bi) (u : Candidate) :=
  SevenClocks.opening p Y (unary B w) 0 0 ++ [choice (unary B w) u]

noncomputable def value (A : Game) (p Y : Bi) (w : FundingShapes.Bi) (u : Candidate) :=
  peak 9 (permit A p Y w u)

noncomputable def left (A : Game) := value A F chain5 (DPrelude.green 2) .bgg
noncomputable def right (A : Game) := value A L stars5 T5.forkTop .bgg
noncomputable def best (A : Game) := max (left A) (right A)

def Wins (p Y : Bi) (w : FundingShapes.Bi) (u : Candidate) :=
  value hit p Y w u = best hit

theorem ready (r : Shift.Order p Y w) (hu : Full u) : Prefix.Ready (opening p Y w u) := by
  obtain ⟨legal,size⟩ := Eight.valid r u hu
  apply (SevenClocks.ready r.row 0 0).snoc _ size.le
  rw [SevenClocks.remaining]
  exact legal

theorem remaining (A : Game) (p Y : Bi) (w : FundingShapes.Bi) (u : Candidate) :
    MustPlay.remaining A (opening p Y w u) = permit A p Y w u := by
  funext T
  apply propext
  rw [opening,Prefix.remainingSnoc,SevenClocks.remaining]
  rfl

theorem clock (A : Game) (p Y : Bi) (w : FundingShapes.Bi) (u : Candidate) :
    Prefix.clock (opening p Y w u) A = 9 + value A p Y w u := by
  rw [Prefix.clock,remaining]
  rfl

theorem split (h : SingleOnly) (r : Shift.Order p Y w) :
    SevenClocks.value hit p Y (unary B w) 0 0 = 1 + value hit p Y w .bgg := by
  obtain ⟨xs,a,b,c⟩ := (peakSpec 8 (Moves p Y w)).1
  obtain ⟨T,tail,rfl,_,_,rest⟩ := h r ⟨a,b,c⟩
  change (T::tail).length = SevenClocks.value hit p Y (unary B w) 0 0 at c
  have len : tail.length = value hit p Y w .bgg := rest.2.2
  rw [List.length_cons] at c
  omega

theorem colour (h : SingleOnly) : W 0 = 9 + best hit := by
  have a : W 0 = 8 + max
      (SevenClocks.value hit F chain5 (unary B (DPrelude.green 2)) 0 0)
      (SevenClocks.value hit L stars5 (unary B T5.forkTop) 0 0) := Seventh.endpoints.1
  rw [split h chains,split h stars] at a
  unfold best left right
  omega

theorem allIff (h : SingleOnly) (r : Shift.Order p Y w) (hu : Full u) :
    (W 0 = 9 + value hit p Y w u ↔ Wins p Y w u) ∧
    (v 0 = 9 + value (wide 0) p Y w u ↔ Wins p Y w u) ∧
    (TREEn.u 0 = 9 + value (Front.allow 0) p Y w u ↔ Wins p Y w u) ∧
    (TREEn.w 0 = 9 + value (Collapse.external 0) p Y w u ↔ Wins p Y w u) ∧
    (TREE 3 = 8 + value anyTree p Y w u ↔ Wins p Y w u) := by
  have first : W 0 = 9 + value hit p Y w u ↔ Wins p Y w u := by
    rw [colour h,Wins]
    omega
  have a := Prefix.iff (ready r hu)
  simp only [clock,first] at a
  exact ⟨first,a.1,a.2.1,a.2.2.1,Iff.trans (by omega) a.2.2.2⟩

theorem wins (h : SingleOnly) (r : Shift.Order p Y w) :
    Wins p Y w .bgg ↔ DFour.Wins p := by
  rw [← (allIff h r full).1,← (BlueOnly.allIff Seventh.gaps r.row).1,split h r]
  omega

private theorem maxClock {A : Game} {n t : Nat}
    (l : n + left A ≤ t) (r : n + right A ≤ t)
    (a : t = n + left A ↔ left hit = best hit)
    (b : t = n + right A ↔ right hit = best hit) :
    t = n + best A := by
  unfold best at *
  omega

theorem endpoints (h : SingleOnly) :
    W 0 = 9 + best hit ∧
    v 0 = 9 + best (wide 0) ∧
    TREEn.u 0 = 9 + best (Front.allow 0) ∧
    TREEn.w 0 = 9 + best (Collapse.external 0) ∧
    TREE 3 = 8 + best anyTree := by
  obtain ⟨_,a,b,c,d⟩ := allIff h chains full
  obtain ⟨_,e,f,g,k⟩ := allIff h stars full
  have ca := ready chains full
  have cb := ready stars full
  refine ⟨colour h,maxClock ?_ ?_ a e,maxClock ?_ ?_ b f,maxClock ?_ ?_ c g,maxClock ?_ ?_ d k⟩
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

theorem tree (h : SingleOnly) : TREE 3 = 8 + best anyTree := (endpoints h).2.2.2.2

theorem sameWinners (h : SingleOnly) (r : Shift.Order p Y w) (hu : Full u) :
    (value (wide 0) p Y w u = best (wide 0) ↔ Wins p Y w u) ∧
    (value (Front.allow 0) p Y w u = best (Front.allow 0) ↔ Wins p Y w u) ∧
    (value (Collapse.external 0) p Y w u = best (Collapse.external 0) ↔ Wins p Y w u) ∧
    (value anyTree p Y w u = best anyTree ↔ Wins p Y w u) := by
  obtain ⟨_,a,b,c,d⟩ := allIff h r hu
  obtain ⟨_,va,vb,vc,vd⟩ := endpoints h
  exact ⟨Iff.trans (by omega) a,Iff.trans (by omega) b,Iff.trans (by omega) c,
    Iff.trans (by omega) d⟩

theorem compare (h : SingleOnly) :
    (left hit ≤ right hit ↔ left anyTree ≤ right anyTree) ∧
    (right hit ≤ left hit ↔ right anyTree ≤ left anyTree) := by
  have a : left anyTree = best anyTree ↔ left hit = best hit := (sameWinners h chains full).2.2.2
  have b : right anyTree = best anyTree ↔ right hit = best hit := (sameWinners h stars full).2.2.2
  unfold best at a b
  omega

theorem tie (h : SingleOnly) : left hit = right hit ↔ left anyTree = right anyTree := by
  obtain ⟨a,b⟩ := compare h
  omega

/-- A different full candidate strictly loses even if the entire
opening order is suboptimal for the global colour game. -/
theorem localStrict (h : SingleOnly) (r : Shift.Order p Y w) (hu : Full u)
    (ne : u ≠ .bgg) : value hit p Y w u < value hit p Y w .bgg := by
  obtain ⟨legal,sz⟩ := Eight.valid r u hu
  obtain ⟨xs,ok,all,len⟩ := (peakSpec 9 (permit hit p Y w u)).1
  let ts := choice (unary B w) u :: xs
  have play : TreeLegal 8 ts := ⟨sz.le,fun _ m => (all _ m).2,ok⟩
  have allow : ∀ T ∈ ts, Moves p Y w T := by
    intro T m
    rcases List.mem_cons.mp m with rfl|m
    · exact legal
    exact (all _ m).1
  have cap : ts.length ≤ SevenClocks.value hit p Y (unary B w) 0 0 :=
    (peakSpec 8 (Moves p Y w)).2 _ play allow
  have eq : ts.length = value hit p Y w u + 1 := by
    rw [show ts = _ :: xs from rfl,List.length_cons,len]
    rfl
  by_contra loss
  have opt : Best 8 (Moves p Y w) ts := by
    refine ⟨play,allow,?_⟩
    change ts.length = SevenClocks.value hit p Y (unary B w) 0 0
    rw [split h r] at cap ⊢
    omega
  obtain ⟨T,tail,same,sub,_⟩ := h r opt
  have head : choice (unary B w) u = T := (List.cons.inj same).1
  exact ne (Eight.distinct r.payload u .bgg hu full (head.symm ▸ sub))

theorem winsIff (h : SingleOnly) (r : Shift.Order p Y w) (hu : Full u) :
    Wins p Y w u ↔ u = .bgg ∧ DFour.Wins p := by
  have le : value hit p Y w .bgg ≤ best hit := by
    rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact Nat.le_max_left _ _
    exact Nat.le_max_right _ _
  by_cases same : u = .bgg
  · subst u
    simpa using wins h r
  have lt := (localStrict h r hu same).trans_le le
  exact ⟨fun win => (lt.ne win).elim,fun m => (same m.1).elim⟩

theorem loser (h : SingleOnly) (r : Shift.Order p Y w) (hu : Full u)
    (lost : ¬ Wins p Y w u) :
    9 + value hit p Y w u < W 0 ∧
    9 + value (wide 0) p Y w u < v 0 ∧
    9 + value (Front.allow 0) p Y w u < TREEn.u 0 ∧
    9 + value (Collapse.external 0) p Y w u < TREEn.w 0 ∧
    8 + value anyTree p Y w u < TREE 3 := by
  have a := ready r hu
  have m := Prefix.capColour a
  have n := Prefix.capWide a
  have o := Prefix.capFront a
  have t := Prefix.capHeight a
  have b := Prefix.capTree a
  rw [clock] at m n o t b
  obtain ⟨aa,ab,ac,ad,ae⟩ := allIff h r hu
  exact ⟨Nat.lt_of_le_of_ne m (fun e => lost (aa.mp e.symm)),
    Nat.lt_of_le_of_ne n (fun e => lost (ab.mp e.symm)),
    Nat.lt_of_le_of_ne o (fun e => lost (ac.mp e.symm)),
    Nat.lt_of_le_of_ne t (fun e => lost (ad.mp e.symm)),
    Nat.lt_of_le_of_ne (by omega) (fun e => lost (ae.mp e.symm))⟩

theorem strict (h : SingleOnly) (r : Shift.Order p Y w) (hu : Full u)
    (ne : u ≠ .bgg) :
    9 + value hit p Y w u < W 0 ∧
    9 + value (wide 0) p Y w u < v 0 ∧
    9 + value (Front.allow 0) p Y w u < TREEn.u 0 ∧
    9 + value (Collapse.external 0) p Y w u < TREEn.w 0 ∧
    8 + value anyTree p Y w u < TREE 3 :=
  loser h r hu (fun win => ne ((winsIff h r hu).mp win).1)

#print axioms localStrict
#print axioms winsIff
#print axioms loser
#print axioms strict
#print axioms endpoints
#print axioms tree
#print axioms allIff
#print axioms compare
#print axioms tie
end TreeThree.EightClocks
