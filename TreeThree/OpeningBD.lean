import TreeThree.OpeningBDSite
import TreeThree.OpeningOffset

/-! B into D. A zero root becomes one and receives an extra 01 arm.
In the other case all zeros are leaves. Add a one root with a fresh
zero leaf beside the old tree. The two initial chains 0111, 011
cannot enter either type of code. -/
namespace TreeThree.OpeningBD
open TreeResearch Small Opening OpeningMark OpeningOffset
open StandardTree (Anc anti refl)
open NativeAddresses (root above)
open Site (leaf parent New)

abbrev Double (T : Bi) := Fin (T.n+2)
abbrev a (T : Bi) : Double T := 0
abbrev b (T : Bi) : Double T := (0 : New T).succ
abbrev keep {T : Bi} (i : V T) : Double T := i.succ.succ

noncomputable def centre (T : Bi) := (leaf T (root T)).insert 0 (fun _ => 1)
noncomputable def arm (T : Bi) :=
  (leaf (centre T) (0 : New T)).insert 1 (centre T).colour
noncomputable def high (T : Bi) := (parent T).insert 1 T.colour
noncomputable def side (T : Bi) :=
  (leaf (high T) (0 : New T)).insert 0 (high T).colour

variable {S T : Bi}

private theorem cases2 (x : Double T) : x = a T ∨ x = b T ∨ ∃ i : V T, x = keep i := by
  cases x using Fin.cases with
  | zero => exact .inl rfl
  | succ y =>
    cases y using Fin.cases with
    | zero => exact .inr (.inl rfl)
    | succ i => exact .inr (.inr ⟨i,rfl⟩)

private theorem keep_inj {x y : V T} (h : keep x = keep y) : x=y :=
  Fin.succ_inj.mp (Fin.succ_inj.mp h)

private theorem armZero (T : Bi) (x : Double T) : (arm T).colour x = 0 ↔ x = b T := by
  rcases cases2 x with rfl|rfl|⟨i,rfl⟩
  · have c : (arm T).colour (a T) = 1 := Site.c0 ..
    rw [c]
    exact iff_of_false (by decide) (Ne.symm (Fin.succ_ne_zero _))
  · exact iff_of_true ((Site.cs ..).trans (Site.c0 ..)) rfl
  · have c : (arm T).colour (keep i) = 1 := (Site.cs ..).trans (Site.cs ..)
    rw [c]
    exact iff_of_false (by decide) (fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h))

private theorem armLow (T : Bi) (x : Double T) : Above (arm T) (b T) x ↔ x = a T := by
  rcases cases2 x with rfl|rfl|⟨i,rfl⟩
  · exact iff_of_true ⟨(Site.order ..).mpr ((Site.leafLow ..).mpr (refl _)),Fin.succ_ne_zero _⟩ rfl
  · exact iff_of_false (fun h => h.2 rfl) (Fin.succ_ne_zero _)
  · exact iff_of_false
      (fun h => Site.leafHigh _ _ ((Site.order ..).mp ((Site.oldOrder ..).mp h.1)))
      (Fin.succ_ne_zero _)

private theorem armHigh (T : Bi) (x : Double T) :
    Above (arm T) x (b T) ↔ x = keep (root T) := by
  rcases cases2 x with rfl|rfl|⟨i,rfl⟩
  · exact iff_of_false (fun h => Site.leafHigh _ _ ((Site.order ..).mp h.1))
      (Ne.symm (Fin.succ_ne_zero _))
  · exact iff_of_false (fun h => h.2 rfl) (fun h => (Fin.succ_ne_zero _) (Fin.succ_inj.mp h).symm)
  · constructor
    · intro h
      have top : Anc T i (root T) := (Site.leafLow ..).mp
        ((Site.order ..).mp ((Site.oldOrder ..).mp h.1))
      rw [anti top (above T i)]
    · intro h
      rw [keep_inj h]
      exact ⟨(Site.oldOrder ..).mpr ((Site.order ..).mpr ((Site.leafLow ..).mpr (refl _))),
        fun eq => Fin.succ_ne_zero _ (Fin.succ_inj.mp eq)⟩

private theorem sideTip (T : Bi) : (side T).colour (a T) = 0 := by
  exact Site.c0 ..

private theorem sideRoot (T : Bi) : (side T).colour (b T) = 1 := by
  exact (Site.cs ..).trans (Site.c0 ..)

private theorem sideKeep (T : Bi) (x : V T) :
    (side T).colour (keep x) = T.colour x := by
  exact (Site.cs ..).trans (Site.cs ..)

private theorem sideOld (T : Bi) (i j : V T) :
    (side T).meet (keep i) (keep j) = keep (T.meet i j) := by
  exact (Site.leafMeet ..).trans (congrArg Fin.succ (Site.parentMeet ..))

private theorem armOld (T : Bi) (i j : V T) :
    (arm T).meet (keep i) (keep j) = keep (T.meet i j) := by
  exact (Site.leafMeet ..).trans (congrArg Fin.succ (Site.leafMeet ..))

private theorem sideBase (T : Bi) (i : V T) : Above (side T) (b T) (keep i) :=
  ⟨(Site.oldOrder ..).mpr ((Site.order ..).mpr (Site.parentHigh _)),
    fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h).symm⟩

private theorem sideBelow (T : Bi) (i : V T) : Anc (side T) (keep (root T)) (keep i) :=
  (Site.oldOrder ..).mpr ((Site.oldOrder ..).mpr (above T i))

private theorem sideTop {i : V T} {x : Double T} (h : Anc (side T) (keep i) x) :
    ∃ j : V T, x = keep j := by
  rcases cases2 x with rfl|rfl|rest
  · exact (Site.parentLow _ ((Site.order ..).mp ((Site.leafLow ..).mp
      ((Site.order ..).mp h)))).elim
  · exact (Site.parentLow _ ((Site.order ..).mp ((Site.oldOrder ..).mp h))).elim
  exact rest

private theorem sideHigh {x : Double T} : ¬ Above (side T) x (b T) := by
  rintro ⟨anc,ne⟩
  rcases cases2 x with rfl|rfl|⟨i,rfl⟩
  · exact Site.leafHigh _ _ ((Site.order ..).mp anc)
  · exact ne rfl
  · exact Site.parentLow _ ((Site.order ..).mp ((Site.oldOrder ..).mp anc))

private theorem sideTerminal (ht : after hit B T) (ct : T.colour (root T) = 1)
    {x y : Double T} (hx : (side T).colour x = 0) : ¬ Above (side T) x y := by
  intro lt
  rcases cases2 x with rfl|rfl|⟨i,rfl⟩
  · rcases cases2 y with rfl|rfl|⟨j,rfl⟩
    · exact lt.2 rfl
    · exact Site.leafHigh _ _ ((Site.order ..).mp lt.1)
    · exact Site.leafHigh _ _ ((Site.order ..).mp lt.1)
  · rw [sideRoot] at hx
    contradiction
  · rw [sideKeep] at hx
    obtain ⟨j,rfl⟩ := sideTop lt.1
    have ij : Above T i j := ⟨(Site.oldOrder ..).mp ((Site.oldOrder ..).mp lt.1),
      fun eq => lt.2 (congrArg keep eq)⟩
    rcases bit (T.colour j) with hz|hz
    · exact ht.2.1 (edge_iff.mpr ⟨i,j,hx,hz,ij⟩)
    have ri : Above T (root T) i := ⟨above T i,by rintro rfl; rw [ct] at hx; contradiction⟩
    exact ht.2.2 (path_iff.mpr ⟨root T,i,j,ct,hx,hz,ri,ij⟩)

private theorem rootOnly {x : V T} (h : after hit B T) (t : T.colour (root T) = 0) :
    T.colour x = 0 ↔ x = root T := by
  refine ⟨fun hx => ?_,fun e => e.symm ▸ t⟩
  by_contra ne
  exact h.2.1 (edge_iff.mpr ⟨_,_,t,hx,above T x,Ne.symm ne⟩)

private theorem armArm (hs : after hit B S) (ht : after hit B T)
    (cs : S.colour (root S) = 0) (ct : T.colour (root T) = 0)
    (e : Embedding (arm S) (arm T)) : E S T := by
  have mid := (armZero T _).mp ((e.label (b S)).trans ((armZero S _).mpr rfl))
  have tip : e.f (a S) = a T := by
    have le := mapAbove e ((armLow S _).mpr rfl)
    rw [mid] at le
    exact (armLow T _).mp le
  have top : e.f (keep (root S)) = keep (root T) := by
    have le := mapAbove e ((armHigh S _).mpr rfl)
    rw [mid] at le
    exact (armHigh T _).mp le
  have each (x : V S) : ∃ j : V T, e.f (keep x) = keep j := by
    rcases cases2 (T:=T) (e.f (keep x)) with eq|eq|hit
    · exact (Fin.succ_ne_zero _ (e.inj (eq.trans tip.symm))).elim
    · exact (Fin.succ_ne_zero _ (Fin.succ_inj.mp (e.inj (eq.trans mid.symm)))).elim
    exact hit
  let f (x : V S) := (each x).choose
  have old (x : V S) : e.f (keep x) = keep (f x) := (each x).choose_spec
  have inj {x y} (eq : f x = f y) : x=y :=
    keep_inj (e.inj ((old x).trans ((congrArg keep eq).trans (old y).symm)))
  have base : f (root S) = root T := keep_inj ((old _).symm.trans top)
  refine ⟨⟨f,inj,?_,?_⟩⟩
  · intro x
    apply sameBit (c:=0)
    rw [rootOnly ht ct,rootOnly hs cs,←base]
    exact ⟨inj,congrArg _⟩
  · intro x y
    have inf := e.infimum (keep x) (keep y)
    rw [armOld,old,old,old,armOld] at inf
    exact keep_inj inf

private theorem sideSide (cs : S.colour (root S) = 1)
    (e : Embedding (side S) (side T)) : E S T := by
  have rootHit : ∃ j : V T, e.f (keep (root S)) = keep j := by
    rcases cases2 (T:=T) (e.f (keep (root S))) with eq|eq|hit
    · have c := e.label (keep (root S))
      rw [eq,sideTip,sideKeep,cs] at c
      contradiction
    · have aboveRoot := mapAbove e (sideBase S (root S))
      rw [eq] at aboveRoot
      exact (sideHigh aboveRoot).elim
    exact hit
  obtain ⟨j,hj⟩ := rootHit
  have each (x : V S) : ∃ i : V T, e.f (keep x) = keep i := by
    have bound := mapAnc e (sideBelow S x)
    rw [hj] at bound
    exact sideTop bound
  let f (x : V S) := (each x).choose
  have old (x : V S) : e.f (keep x) = keep (f x) := (each x).choose_spec
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro x y eq
    exact keep_inj (e.inj ((old x).trans ((congrArg keep eq).trans (old y).symm)))
  · intro x
    have c := e.label (keep x)
    rwa [old,sideKeep,sideKeep] at c
  · intro x y
    have inf := e.infimum (keep x) (keep y)
    rw [sideOld,old,old,old,sideOld] at inf
    exact keep_inj inf

noncomputable def code (T : Bi) :=
  if T.colour (root T) = 0 then arm T else side T

theorem reflect (hs : after hit B S) (ht : after hit B T)
    (cmp : E (code S) (code T)) : E S T := by
  unfold code at cmp
  split at cmp <;> split at cmp <;> obtain ⟨e⟩ := cmp
  · exact armArm hs ht (by assumption) (by assumption) e
  · have low := mapAbove e ((armLow S _).mpr rfl)
    have cz := (e.label (b S)).trans ((armZero S _).mpr rfl)
    exact (sideTerminal ht ((bit _).resolve_left (by assumption)) cz low).elim
  · obtain ⟨x,hx⟩ := zeroExists hs.1
    have c1 := (armZero T _).mp ((e.label (a S)).trans (sideTip S))
    have c2 := (armZero T _).mp ((e.label (keep x)).trans ((sideKeep S x).trans hx))
    exact (Fin.succ_ne_zero _ (e.inj (c2.trans c1.symm))).elim
  · exact sideSide ((bit _).resolve_left (by assumption)) e

/-- Every zero has at most one strict descendant, of colour one. -/
theorem short (ht : after hit B T) (x : V (code T)) (hx : (code T).colour x = 0)
    (y : V (code T)) (xy : Above (code T) x y) :
    (code T).colour y = 1 ∧ ∀ z, Above (code T) x z → z=y := by
  revert x hx y xy
  let prop (U : Bi) := ∀ x, U.colour x = 0 → ∀ y, Above U x y →
    U.colour y = 1 ∧ ∀ z, Above U x z → z = y
  change prop (code T)
  unfold code
  split <;> intro x hx y xy
  · have eq := (armZero T _).mp hx
    rw [eq] at xy ⊢
    have tip := (armLow T _).mp xy
    exact ⟨by rw [tip]; exact Site.c0 ..,fun z hz => ((armLow T z).mp hz).trans tip.symm⟩
  · exact (sideTerminal ht ((bit _).resolve_left (by assumption)) hx xy).elim

theorem permitted (T : Bi) (ht : after hit B T) : after hit D (code T) := by
  refine ⟨?_,?_,?_⟩
  · unfold code
    split
    · exact fun all => (by decide : (0 : Bit) ≠ 1)
        (((armZero T _).mpr rfl).symm.trans (all (b T)))
    · exact fun all => (by decide : (0 : Bit) ≠ 1) ((sideTip T).symm.trans (all _))
  · intro bad
    obtain ⟨x,y,hx,hy,xy⟩ := edge_iff.mp bad
    exact (by decide : (0 : Bit) ≠ 1) (hy.symm.trans (short ht x hx y xy).1)
  · intro bad
    obtain ⟨x,y,z,hx,_,_,xy,xz,ne,_⟩ := three_iff.mp bad
    exact ne ((short ht x hx y xy).2 z xz).symm

def four : Bi where
  n := 4
  nonempty := by decide
  colour i := if i=0 then 0 else 1
  meet i j := if i.val ≤ j.val then i else j
  idem := by decide
  comm := by decide
  assoc := by decide
  ancestorsLinear := by decide

private theorem avoid (ht : after hit B T) : ¬ E (path 0 1 1) (code T) := by
  intro bad
  obtain ⟨x,y,z,hx,_,_,xy,yz⟩ := path_iff.mp bad
  exact yz.2 ((short ht x hx y xy).2 z (above_trans xy yz)).symm

theorem transfer : 2 + score hit B ≤ score hit D := by
  refine offset (p:=B) (q:=D) [four,path 0 1 1] (by decide +kernel) code ?_
    permitted ?_ (fun hs ht => reflect hs ht)
  · intro T _
    unfold code
    split <;> exact Nat.le_refl _
  · intro U hu T ht cmp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl
    · obtain ⟨e⟩ := cmp
      obtain ⟨f⟩ := Alphabet.fits_iff.mp (by decide +kernel :
        Alphabet.fits (path 0 1 1) four = true)
      exact avoid ht ⟨e.comp f⟩
    exact avoid ht cmp

#print axioms reflect
#print axioms short
#print axioms transfer
end TreeThree.OpeningBD
