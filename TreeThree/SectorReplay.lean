import TreeThree.SectorMoved

/-! Every changed pair and filler receives the deleted pair. -/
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

variable {A D : Tree 1} {pre tail ys : List Trio}
variable {P : Trio → Prop} {S : Tree 1 → Prop}
variable {J : Trio → Prop}
def Guarded (n : Nat) (A C : Tree 1) (x : Trio) :=
  ∃ W, x = row (n+1) A W ∧ Big (n+1) W ∧ E (spike n) W ∧ E C W ∧ ∀ T V,
    ¬ E (guard n C) T → ¬ E (guard n C) V → ¬ E W (box n C T V)

theorem Moved.reject (b : Pivot n s P S J A C) (h : Moved P J n A C x y) (f : Guarded n A C z) :
    ¬ Match z y := by
  have hn := b.hn
  obtain ⟨W,rfl,w,a,c,m⟩ := f
  cases h with
  | keep _ _ z => exact fun e => z (TrioNext.law.trans
      (MixOrder.vec (ProfileTrees.law.refl _) (ProfileTrees.law.refl _) c) e)
  | send _ t v u d =>
    intro e
    rcases PairStart.compare (by omega : 6 ≤ n+1) b.a (boxBig hn b.c t v) e with p|p
    · exact m _ _ u d p.2
    exact b.outside (b.grow b.spike (ProfileTrees.law.trans a p.2))

theorem Pivot.translate (b : Pivot n s P S J A C) (p : Play t xs) (m : ∀ x ∈ xs, P x)
    (miss : ∀ x ∈ xs, ¬ Match (row (n+1) A C) x) (stop : Freeze n A J xs) :
    ∃ ys, Play (t+(s+3)) ys ∧ ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, Moved P J n A C x y := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons x xs ih =>
    by_cases r : Proper n A x
    · exact ⟨_,TreeResearch.relax p (Nat.le_add_right _ _),rfl,fun y i =>
        ⟨y,i,.keep (m y i) (stop [] x xs rfl r y i) (miss y i)⟩⟩
    obtain ⟨y,h,a⟩ := b.shift (m _ (.head _)) (miss _ (.head _)) r
    obtain ⟨ys,q,l,k⟩ := ih p.2.2 (fun z i => m z (.tail _ i)) (fun z i => miss z (.tail _ i))
      (fun pre z tail e => stop (x::pre) z tail (by rw [e]; rfl))
    rw [show t+1+(s+3) = t+(s+3)+1 by omega] at q
    refine ⟨y::ys,⟨(h.info b).2.2.trans (Nat.add_le_add_right p.1 _),?_,q⟩,by simp [l],?_⟩
    · intro z i e
      obtain ⟨w,j,f⟩ := k _ i
      exact p.2.1 w j (h.back b a f e)
    intro z i
    rcases List.mem_cons.mp i with rfl|i
    · exact ⟨_,.head _,h⟩
    obtain ⟨w,j,f⟩ := k _ i
    exact ⟨_,.tail _ j,f⟩

def Prepared (n : Nat) (P J : Trio → Prop) (A C : Tree 1) (x : Trio) :=
  P x ∧ ¬ J x ∧ ∀ u, Guarded n A C u → ¬ Match u x

theorem Pivot.play (b : Pivot n s P S J A C) (p : Play s (x::xs)) (m : ∀ u ∈ xs, P u)
    (g : Both x (row (n+1) A C)) (stop : Freeze n A J xs) :
    ∃ ys, Play (2*s+4) ys ∧ ys.length = xs.length ∧
      ∀ y ∈ ys, Prepared n P J A C y ∧ ∃ u ∈ xs, Moved P J n A C u y := by
  obtain ⟨ys,q,l,k⟩ := b.translate p.2.2 m
    (fun u i e => p.2.1 _ i (TrioNext.law.trans g.1 e)) stop
  rw [show s+1+(s+3) = 2*s+4 by omega] at q
  refine ⟨ys,q,l,fun y i => ?_⟩
  refine ⟨?_,k _ i⟩
  obtain ⟨_,_,f⟩ := k _ i
  exact ⟨(f.info b).1,(f.info b).2.1,fun _ h => f.reject b h⟩

#print axioms Moved.reject
#print axioms Pivot.translate
#print axioms Pivot.play
end TreeThree.AfterSpike
end
