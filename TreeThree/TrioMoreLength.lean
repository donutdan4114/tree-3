import TreeThree.TrioMoreShift

/-! Recurrences for two residual maxima of the triple game. The
parameters below count the total shared by the three branches. -/
namespace TreeThree.TrioMore
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open T5 (frame arms high)
open EightCover (two)
open MixedOrder (Fits frameEnter)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total matchRoot upGreen highGreen highSize)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open Phase (Best)
open Trio

variable {w A D X Y Z : Bi} {T U V : Small.Bi} {a b : Fin 3 → Bi}
  {t k j n : Nat} {xs : List Small.Bi}

open GoucherRuns (weak)

theorem largePairIff (s : Payload w) :
    LargePair w T ↔ ∃ A D, ¬ Has A ∧ ¬ Has D ∧ 3 ≤ A.nodes.length ∧ 3 ≤ D.nodes.length ∧
      SameTree (root w (low A D)) T := by
  refine ⟨largeArms s,?_⟩
  rintro ⟨A,D,c,d,l,m,e⟩
  exact ⟨bothOf s c d (by omega) (by omega) e,pairStop s e l m⟩

theorem largeTripleIff (s : Payload w) :
    LargeTriple w T ↔ ∃ a, Plain a ∧ (∀ i, 3 ≤ (a i).nodes.length) ∧ SameTree (root w a) T := by
  constructor
  · rintro ⟨g,h⟩
    exact (edgeOrLarge s g).resolve_left (fun e => h (down e))
  rintro ⟨a,p,l,e⟩
  exact ⟨(thickCriterion s p e).mpr (fun i => (by decide : 2≤3).trans (l i)),
    tripleStop s e l⟩

def Restrict (K : (Fin 3 → Bi) → Prop) (w : Bi) (T : Small.Bi) :=
  ∃ a, Plain a ∧ K a ∧ SameTree (root w a) T

def onlyPair (a : Fin 3 → Bi) := a 0 = leaf C ∧
  3 ≤ (a 1).nodes.length ∧ 3 ≤ (a 2).nodes.length

theorem pairRestrict (s : Payload w) : LargePair w = Restrict onlyPair w := by
  funext T
  rw [Restrict,largePairIff s]
  apply propext
  constructor
  · rintro ⟨A,D,c,d,l,m,e⟩
    exact ⟨_,lowPlain c d,⟨rfl,l,m⟩,e⟩
  rintro ⟨a,p,⟨v,l,m⟩,e⟩
  have eq : low (a 1) (a 2) = a := by
    funext i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact v.symm
    · rfl
    rfl
  exact ⟨_,_,p 1,p 2,l,m,by rwa [eq]⟩

theorem tripleRestrict (s : Payload w) :
    LargeTriple w = Restrict (fun a => ∀ i, 3 ≤ (a i).nodes.length) w :=
  funext (fun _ => propext (largeTripleIff s))

theorem changeFrame (s : Payload w) (r : Payload X)
    (K : (Fin 3 → Bi) → Prop) (t : Nat) :
    peak t (Restrict K w) ≤ peak t (Restrict K X) := by
  let S := {a : Fin 3 → Bi // Plain a ∧ K a}
  obtain ⟨ys,ok,p,len⟩ := (peakSpec t (Restrict K w)).1
  have src (T) (h : Restrict K w T) : ∃ i : S, SameTree (root w i.val) T := by
    obtain ⟨a,u,k,e⟩ := h
    exact ⟨⟨a,u,k⟩,e⟩
  have dest (i : S) : Restrict K X (real (root X i.val)) :=
    ⟨i.val,i.property.1,i.property.2,idTree _⟩
  obtain ⟨us,leg,q,l,_⟩ := liftGame (k:=t) (fun i : S => root w i.val)
    (fun i => root X i.val) (fun _ j e => cmp w (matchRoot r j.property.1 e))
    (fun _ => by rw [rootSize s,rootSize r]) src dest ok p
  rw [←len,←l]
  exact (peakSpec ..).2 us leg q

noncomputable def pair (t : Nat) := peak (t+5) (LargePair (DPrelude.green 2))
noncomputable def triple (t : Nat) := peak (t+5) (LargeTriple (DPrelude.green 2))
theorem plain : Payload (DPrelude.green 2) := .inl rfl

theorem pairEq (s : Payload w) (t : Nat) : peak (t+5) (LargePair w) = pair t := by
  rw [pair,pairRestrict s,pairRestrict plain]
  exact Nat.le_antisymm (changeFrame s plain ..) (changeFrame plain s ..)

theorem tripleEq (s : Payload w) (t : Nat) : peak (t+5) (LargeTriple w) = triple t := by
  rw [triple,tripleRestrict s,tripleRestrict plain]
  exact Nat.le_antisymm (changeFrame s plain ..) (changeFrame plain s ..)

theorem middleLength (h : 26 ≤ t) :
    middle t + 1 = pair t + weak (t + pair t - 4) := by
  obtain ⟨xs,ok,a,len⟩ := (peakSpec (t+5) (Both (DPrelude.green 2))).1
  obtain ⟨pre,tail,rfl,b,c⟩ := cutMiddle plain (by omega) (xs:=xs) ⟨ok,a,len⟩
  have n := b.2.2.trans (pairEq plain t)
  have m := lastLength plain (t:=t+5+pre.length) (by omega)
  rw [← c.2.2,n,show t+5+pair t - 9 = t+pair t - 4 by omega] at m
  rw [← middleEq plain,←len,List.length_append,n,Nat.add_assoc,m]

theorem thickLength (h : 26 ≤ t) :
    thick t = triple t + middle (t + triple t - 1) := by
  obtain ⟨xs,ok,a,len⟩ := (peakSpec (t+5) (AllThree (DPrelude.green 2))).1
  obtain ⟨pre,tail,rfl,b,c⟩ := cutThick plain (by omega) (xs:=xs) ⟨ok,a,len⟩
  have n := b.2.2.trans (tripleEq plain t)
  rw [← thickEq plain,←len,List.length_append,c.2.2,n,
    show t+5+triple t = t+triple t-1+5+1 by omega,price plain,middleEq plain]

#print axioms largePairIff
#print axioms largeTripleIff
#print axioms pairEq
#print axioms tripleEq
#print axioms thickLength
#print axioms middleLength

end TreeThree.TrioMore
