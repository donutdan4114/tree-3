import TreeThree.AfterSpikeDefeat
import TreeThree.AfterSpikeShort
import TreeThree.AfterSpikeDouble
import TreeThree.AfterSpikeSide

/-! Force the second strict pair and remove it from the unknown length. -/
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

open MiddleCut (Pairs)
open MiddleSingle (Large)

theorem encoders (hn : 5 ≤ n) (i : Fin 8) (nz : i ≠ 0) :
    Nonempty (Encoder n (partner n i)) := by
  rcases (by decide : ∀ j : Fin 8, j ≠ 0 →
    j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7) i nz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact graftCase hn (V:=chain 3) (.inl rfl)
  · exact graftCase hn (V:=up (bush 2)) (.inr (.inl rfl))
  · exact graftCase hn (V:=fork tip (chain 1)) (.inr (.inr rfl))
  · exact shortCases hn (C:=PairStart.aa (n+1)) (.inl rfl)
  · exact shortCases hn (C:=PairStart.ff (n+1)) (.inr rfl)
  · exact doubleCase hn
  exact sideCase hn

def winner (n : Nat) := row (n+1) (spike n) (m0 n)

theorem forced (eq : n+1 = leaves-1) (opt : Opt (3*(n+4)+3) (Rest n) (x::xs)) :
    Both x (winner n) := by
  obtain ⟨i,g⟩ := eight eq opt
  by_cases z : i = 0
  · subst i
    exact g
  obtain ⟨c⟩ := encoders (n:=n) (by unfold leaves at eq; omega) i z
  exact (defeat eq c opt g).elim

theorem nonempty (eq : n+1 = leaves-1) (opt : Opt (3*(n+4)+3) (Rest n) xs) : xs ≠ [] := by
  obtain ⟨ws,p,l,h⟩ := warmSupply eq
  have := opt.2.2 _ p (fun u m => (h u m).1)
  intro e
  rw [e,List.length_nil] at this
  omega

theorem firstTwo (eq : n+1 = leaves-1) (opt : Opt (3*(n+4)+2) (Pairs (n+1)) xs) :
    ∃ x y tail, xs=x::y::tail ∧ Both x (StrictSeeds.pair n 0 0) ∧ Both y (winner n) := by
  obtain ⟨pre,tail,rfl,l,_⟩ := PairStart.split eq le_rfl opt
  cases pre with
  | nil => exact (Inside.nonempty eq l rfl).elim
  | cons x ys =>
    have a := Inside.after eq l
    cases ys with
    | nil => exact (nonempty eq a rfl).elim
    | cons y zs => exact ⟨x,y,zs++tail,rfl,Inside.strictFirst eq l,forced eq a⟩

def Remaining (n : Nat) (x : Trio) := Rest n x ∧ ¬ Match (winner n) x

theorem after (eq : n+1 = leaves-1) (opt : Opt (3*(n+4)+3) (Rest n) (x::xs)) :
    Opt (3*(n+4)+4) (Remaining n) xs := by
  have h := forced eq opt
  have r : TrioNext.Live (Rest n) [x] = Remaining n := by
    funext y
    apply propext
    simp only [TrioNext.Live,Remaining,List.forall_mem_singleton]
    exact and_congr_right (fun _ => ⟨fun a e => a (TrioNext.law.trans h.1 e),
      fun a e => a (TrioNext.law.trans h.2 e)⟩)
  rw [←r]
  exact TrioNext.Opt.suffix (pre:=[x]) opt

theorem length (eq : n+1 = leaves-1) :
    ∃ g, Trio.Maximum (Remaining n) (3*(n+4)+4) g ∧
      FivePair.pairs 2 = 2+g+peak (n+4+4+g) (MarkedCut.mid (n+1)) := by
  obtain ⟨p,h,z⟩ := Inside.length eq
  obtain ⟨us,a,b,rfl⟩ := h.1
  have opt := TrioNext.ofMaximum h a b rfl
  cases us with
  | nil => exact (nonempty eq opt rfl).elim
  | cons x us =>
    have u := after eq opt
    refine ⟨us.length,⟨⟨_,u.1,u.2.1,rfl⟩,u.2.2⟩,?_⟩
    rw [z,List.length_cons,show n+4+3+(us.length+1) = n+4+4+us.length by omega]
    omega

#print axioms encoders
#print axioms forced
#print axioms nonempty
#print axioms firstTwo
#print axioms after
#print axioms length
end TreeThree.AfterSpike
end
