import TreeThree.AfterSpikeBox

/-! Leave the quiet pairs unchanged and put all other pairs behind the guard. -/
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
open MiddleSingle (Large)
open StrictSeeds (spike form)
open MixPair (pack packSize)
open Inside (Rest)
open TrioNext (Opt)
variable {n s : Nat} {A C T V W U X Y : Tree 1} {x y z : Trio} {xs : List Trio}

structure Base (n : Nat) (A C : Tree 1) : Prop where
  hn : 5 ≤ n
  a : Big (n+1) A
  c : Big (n+1) C
  sa : A.n = n+5
  sc : C.n = n+6
  miss : ¬ E (spike n) A

theorem clear (b : Base n A C) (v : Big (n+1) V) (no : ¬ E (spike n) V)
    (avoid : ¬ Match (row (n+1) A C) (row (n+1) T V)) (q : ¬ Quiet n A T V) :
    ¬ E (guard n C) T ∧ ¬ E (guard n C) V := by
  refine ⟨fun e => ?_,fun e => no (ProfileTrees.law.trans (left _ _) e)⟩
  have a : E (spike n) T := ProfileTrees.law.trans (left _ _) e
  have c : E C T := ProfileTrees.law.trans (right _ _) e
  have bad : ¬ E A V := fun h => avoid
    (MixOrder.either (ProfileTrees.law.refl _) (.inr ⟨h,c⟩))
  apply q
  refine ⟨fun u => b.miss (ProfileTrees.law.trans a u),?_,.inr (fun u => u.elim no bad)⟩
  intro h
  have sz := ProfileTrees.mono h
  have := v.2
  have := b.sa
  exact bad (TrioNext.reverse h (by omega))

inductive Change (n : Nat) (A C : Tree 1) (x : Trio) : Trio → Prop
  | keep {T V} (g : Both x (row (n+1) T V)) (t : Big (n+1) T) (v : Big (n+1) V)
      (no : ¬ E (spike n) V) (q : Quiet n A T V) : Change n A C x (row (n+1) T V)
  | use {T V} (g : Both x (row (n+1) T V)) (t : Big (n+1) T) (v : Big (n+1) V)
      (u : ¬ E (guard n C) T) (w : ¬ E (guard n C) V) :
      Change n A C x (row (n+1) A (box n C T V))

theorem change (b : Base n A C) (h : Rest n x) (e : ¬ Match (row (n+1) A C) x) :
    ∃ y, Change n A C x y := by
  obtain ⟨T,V,g,t,v,no⟩ := InsideNext.orient h
  by_cases q : Quiet n A T V
  · exact ⟨_,.keep g t v no q⟩
  obtain ⟨u,w⟩ := clear b v no (fun m => e (TrioNext.law.trans m g.2)) q
  exact ⟨_,.use g t v u w⟩

theorem Change.valid (b : Base n A C) (a : Change n A C x y) : Rest n y := by
  cases a with
  | keep _ t v no _ => exact (Inside.rest b.hn _ _ t v).mpr (.inr no)
  | use _ t v _ _ => exact (Inside.rest b.hn _ _ b.a (boxBig b.hn b.c t v)).mpr (.inl b.miss)

theorem Change.cost (b : Base n A C) (a : Change n A C x y) :
    QuadPhase.cost y ≤ QuadPhase.cost x + 4*(n+4) := by
  have := b.hn
  have := b.sa
  have := b.sc
  cases a with
  | keep g _ _ _ _ => rw [g.price,row,cost3]; omega
  | use g _ _ _ _ => rw [g.price,row,cost3,boxSize]; omega

theorem Change.excludes (b : Base n A C) (a : Change n A C x y) (h : Warm n A z) :
    ¬ Match z y := by
  cases a with
  | keep _ t v _ q => exact stopWarm q b.hn h t v
  | use _ t v _ _ =>
    obtain ⟨_,_,g,_,_,l,r⟩ := h
    intro e
    have hn := b.hn
    rcases PairStart.compare (by omega) b.a (boxBig b.hn b.c t v)
      (TrioNext.law.trans g.2 e) with u|u
    · exact l u.1
    exact r u.2

theorem Change.back {p q : Trio} (b : Base n A C) (a : Change n A C x p)
    (a' : Change n A C y q) (e : Match p q) : Match x y := by
  have hn := b.hn
  have hk : 6 ≤ n+1 := by omega
  cases a with
  | keep g t v _ z =>
    cases a' with
    | keep g' _ _ _ _ => exact TrioNext.law.trans g.1 (TrioNext.law.trans e g'.2)
    | use _ u w _ _ =>
      rcases PairStart.compare hk b.a (boxBig hn b.c u w) e with h|h
      · exact (z.1 h.1).elim
      exact (z.2.1 h.2).elim
  | use g t v _ _ =>
    cases a' with
    | keep _ u w _ z => exact (stopBox z hn u w e).elim
    | use g' u w m l =>
      rcases PairStart.compare hk b.a (boxBig hn b.c u w) e with h|h
      · exact TrioNext.law.trans g.1 (TrioNext.law.trans
          (MixOrder.either (ProfileTrees.law.refl _) (MixPair.reflect m l h.2)) g'.2)
      exact (b.miss (ProfileTrees.law.trans (spikeBox ..) h.2)).elim

#print axioms clear
#print axioms change
#print axioms Change.valid
#print axioms Change.cost
#print axioms Change.excludes
#print axioms Change.back
end TreeThree.AfterSpike
end
