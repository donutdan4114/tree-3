import TreeThree.AfterSpikeSpec
import TreeThree.AfterSpikeWarm

noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project child align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize left right)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open MixPair (pack packSize)
open Inside (Rest Safe m0 m1 markerSizes)
open AfterSpikeCode (Input)
open TrioNext (Opt)
variable {n s t p q : Nat} {C T V W U X Y : Tree 1} {x y z : Trio} {xs : List Trio}

open ArmReplay (stem stemIn stemSize)
structure Frame where
  a : Tree 1
  b : Tree 1

def frameRow (n : Nat) (g : Frame) (p : Nat) := row (n+1) (stem g.a p) g.b

/-- Every image is mixed, including the image of an unmixed pair.
The fixed second arm of a packet is incomparable with every variable second arm. -/
inductive Render (c : Encoder n C) (x : Trio) : Frame → Prop
  | single {T V} (g : Both x (row (n+1) T V)) (t : Big (n+1) T) (v : Big (n+1) V)
      (hit : E (spike n) T) (miss : Input n C V) :
      Render c x ⟨fork tip T,stem (c.f V) 3⟩
  | both {T V} (g : Both x (row (n+1) T V)) (t : Big (n+1) T) (v : Big (n+1) V)
      (l : ¬ E (spike n) T) (r : ¬ E (spike n) V) :
      Render c x ⟨pack (spike n) T V,m1 n⟩

theorem render (c : Encoder n C) (h : Rest n x) (e : ¬ Match (row (n+1) (spike n) C) x) :
    ∃ g, Render c x g := by
  obtain ⟨T,V,g,t,v,no⟩ := InsideNext.orient h
  by_cases hit : E (spike n) T
  · exact ⟨_,.single g t v hit ⟨v.1.2,no,fun a => e (TrioNext.law.trans
      (MixOrder.either (ProfileTrees.law.refl _) (.inl ⟨hit,a⟩)) g.2)⟩⟩
  exact ⟨_,.both g t v hit no⟩

variable {c : Encoder n C} {a b : Frame}

private theorem bigStem (hn : 5 ≤ n) (h : Big (n+1) T) (p) : Big (n+1) (stem T p) := by
  refine ⟨MiddlePacket.stemMid (by omega) h.1 p,?_⟩
  rw [stemSize]; exact h.2.trans_le (Nat.le_add_right _ _)

private theorem safeStem (h : Safe n T) (p) : Safe n (stem T p) := by
  induction p with
  | zero => exact h
  | succ _ ih => exact Safe.node (by omega : 1 < n+2) (fun _ => ih)

theorem Render.valid (hn : 5 ≤ n) (h : Render c x a) (p) :
    Big (n+1) (stem a.a p) ∧ Big (n+1) a.b ∧ E (spike n) (stem a.a p) ∧
      ¬ E (spike n) a.b ∧ ¬ E (m0 n) a.b ∧
      (¬ E (m1 n) a.b ∨ ∀ W, WarmArm n W → ¬ E W (stem a.a p)) := by
  cases h with
  | @single T V _ t v hit m =>
    obtain ⟨s,b,_⟩ := c.good _ v m
    have z := (safeStem s 3).2
    have large : Big (n+1) (fork tip T) := by
      refine ⟨⟨ProfileTrees.law.trans t.1.1 (right _ _),
        Extra.noFork (by omega) (noSmall (by rw [RayShape.tipSize,bSize]; omega)) t.1.2⟩,?_⟩
      rw [forkSize]; have := t.2; omega
    exact ⟨bigStem hn large p,bigStem hn b 3,ProfileTrees.law.trans hit
      (ProfileTrees.law.trans (right _ _) (stemIn _ _)),fun u => z (.inl u),
      fun u => z (.inr (.inl u)),.inl (fun u => z (.inr (.inr u)))⟩
  | @both T V _ t v l r =>
    obtain ⟨s,_,m⟩ := InsideWarm.markers hn
    obtain ⟨_,i,j⟩ := InsideWarm.exclusions hn
    have large : Big (n+1) (pack (spike n) T V) := by
      refine ⟨MiddlePacket.packMid (by omega) s.1 t.1.2 v.1.2,?_⟩
      rw [packSize]; have := s.2; omega
    refine ⟨bigStem hn large p,m,ProfileTrees.law.trans
      (child ![spike n,T,V] 0) (stemIn (pack _ _ _) _),i,j,.inr ?_⟩
    intro W u
    induction p with
    | zero => exact u.notPack hn l r
    | succ _ ih => exact fun e => ih (u.dive e)

theorem Render.fee (h : Render c x a) : cost (frameRow n a p) ≤ 4*cost x + 2*(n+4)^2 + 5 + p := by
  obtain ⟨s,_,m,_⟩ := markerSizes n
  cases h with
  | single g _ v _ miss =>
    have := (c.good _ v miss).2.2
    simp only [frameRow,row,cost3,stemSize,forkSize,Both.price g,bSize,RayShape.tipSize]
    omega
  | both g _ _ _ _ =>
    simp only [frameRow,row,cost3,stemSize,packSize,Both.price g,bSize,s,m]
    omega

theorem Render.legal (hn : 5 ≤ n) (h : Render c x a) (p) : Rest n (frameRow n a p) := by
  obtain ⟨t,v,_,s,_⟩ := h.valid hn p
  exact (Inside.rest hn _ _ t v).mpr (.inr s)

theorem Render.exclude (hn : 5 ≤ n) (h : Render c x a) (w : WarmRow n y) :
    ¬ Match y (frameRow n a p) := by
  obtain ⟨t,v,_,s,m,g⟩ := h.valid hn p
  exact w.exclude hn t v s m g

#print axioms render
#print axioms Render.valid
#print axioms Render.fee
#print axioms Render.legal
#print axioms Render.exclude
end TreeThree.AfterSpike
end
