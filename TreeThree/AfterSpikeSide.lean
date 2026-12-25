import TreeThree.AfterSpikeSpec
import TreeThree.AfterSpikeLift

/-! The excluded partner is a least middle tree with a tip beside
it. Only unary roots can precede a proper occurrence of the least
middle tree. After lifting the body, the longest chain of strict
ancestors over the marker recovers the removed unary length. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open RayShape (node project align child tip tipIn up upIn upSize)
open GuardPair (fork)
open StarWarm (J)
open Inside (Safe)
open PairStart (Big)
open AfterSpikeCode (Input)
open ArmReplay (stem stemSize stemIn)
variable {n d i j : Nat} {G T V X Y : Tree 1}

private theorem sideAt {f : Fin d → Tree 1} (two : 2 ≤ d)
    (hit : E (up G) (node f)) : E (fork G tip) (node f) := by
  have one : ∃ a, E G (f a) := by
    rcases project hit with ⟨p,_,h⟩|⟨a,h⟩
    · exact ⟨p 0,h 0⟩
    exact ⟨a,ProfileTrees.law.trans (upIn _) h⟩
  obtain ⟨a,h⟩ := one
  let p := Equiv.swap (Fin.castLE two 0) a
  apply align (p ∘ Fin.castLE two) (p.injective.comp (Fin.castLE_injective two))
  intro b
  rcases (by decide : ∀ u : Fin 2, u=0 ∨ u=1) b with rfl|rfl
  · rw [Function.comp_apply,show p (Fin.castLE two 0) = a from Equiv.swap_apply_left _ _]
    exact h
  exact tipIn _

/-- The stripped body may be the least middle itself, so the
hypotheses on it only require the exclusions in Input. -/
theorem sideStrip (T : Tree 1) (h : Input n (fork G tip) T) :
    ∃ i X, Input n (up G) X ∧ E T (stem X i) ∧ T.n = X.n+i := by
  by_cases hit : E (up G) T
  · obtain ⟨m,f,l,r,fee⟩ := RayShape.split T
    have one : m = 1 := by
      have lo : 1 ≤ m := by
        by_contra! zero
        obtain rfl := Nat.eq_zero_of_le_zero (show m ≤ 0 by omega)
        have a := ProfileTrees.mono hit
        have b := G.nonempty
        rw [upSize] at a
        simp [RayShape.total] at fee
        omega
      by_contra ne
      exact h.2.2 (ProfileTrees.law.trans
        (sideAt (by omega : 2 ≤ m) (ProfileTrees.law.trans hit l)) r)
    subst m
    have sub := ProfileTrees.law.trans (child f 0) r
    have low : Input n (fork G tip) (f 0) :=
      ⟨fun e => h.1 (ProfileTrees.law.trans e sub),
       fun e => h.2.1 (ProfileTrees.law.trans e sub),
       fun e => h.2.2 (ProfileTrees.law.trans e sub)⟩
    obtain ⟨i,X,a,b,c⟩ := sideStrip (f 0) low
    rw [RayShape.degOne] at l fee
    rw [upSize] at fee
    exact ⟨i+1,X,a,ProfileTrees.law.trans l (RayShape.extend b),by omega⟩
  exact ⟨0,T,⟨h.1,h.2.1,hit⟩,ProfileTrees.law.refl _,rfl⟩
termination_by T.n
decreasing_by have := RayShape.smaller f 0; omega

private theorem stemOrder (le : i ≤ j) (e : E T V) : E (stem T i) (stem V j) := by
  induction i generalizing j with
  | zero => exact ProfileTrees.law.trans e (stemIn _ _)
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact RayShape.extend (ih (by omega))

/-- Each body receives two ancestors over G and misses three.
Cancelling matching unary roots recovers the length inequality. -/
theorem sideLength (deep : E (up (up G)) X) (cap : ¬ E (up (up (up G))) Y)
    (e : E (stem X i) (stem Y j)) : i ≤ j := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    cases j with
    | zero =>
      have hit := ProfileTrees.law.trans deep (stemIn X i)
      exact (cap (ProfileTrees.law.trans (RayShape.extend hit) e)).elim
    | succ j => exact Nat.succ_le_succ (ih (GuardPair.down e))

private theorem body (h : ∃ A B, X = fork A B) (e : E (stem X i) (stem Y j)) : E X Y := by
  have a := ProfileTrees.law.trans (stemIn _ _) e
  obtain ⟨A,B,rfl⟩ := h
  clear e
  induction j with
  | zero => exact a
  | succ j ih => exact ih (GuardPair.dive a)

private theorem preserve (s : Safe n X) (b : Big (n+1) X) (i : Nat) :
    Safe n (stem X i) ∧ Big (n+1) (stem X i) := by
  have a : Safe n (stem X i) := by
    induction i with
    | zero => exact s
    | succ i ih => exact Safe.node (by omega : 1 < n+2) (fun _ => ih)
  exact ⟨a,⟨ProfileTrees.law.trans b.1.1 (stemIn _ _),a.1⟩,
    by rw [stemSize]; have := b.2; omega⟩

/-- Stripping and restoring ancestors leaves the body's additive
charge unchanged. The input need not be strict in this stronger form. -/
theorem sideCode (hn : 5 ≤ n) :
    ∃ f : Tree 1 → Tree 1,
      (∀ T, Input n (fork (J (n+1)) tip) T →
        Safe n (f T) ∧ Big (n+1) (f T) ∧ (f T).n ≤ T.n+2*(n+4)+2) ∧
      (∀ T V, Input n (fork (J (n+1)) tip) T → Input n (fork (J (n+1)) tip) V →
        E (f T) (f V) → E T V) := by
  have safe : Safe n (J (n+1)) :=
    ⟨(Inside.Clear.least hn).1,(Inside.Clear.least hn).2.1⟩
  have small (X : Tree 1) (h : Input n (J (n+1)) X) :
      Safe n X ∧ ¬ E (J (n+1)) X ∧ X.n ≤ 1*X.n+0 := by
    have clear := Inside.Clear.small h.2.2 h.1
    exact ⟨⟨clear.1,clear.2.1⟩,h.2.2,by omega⟩
  obtain ⟨g,good,back⟩ := AfterSpikeLift.lift
    (P:=J (n+1)) (f:=id) (c:=1) (s:=0) hn safe (ProfileTrees.law.refl _) small
    (fun _ _ _ _ e => e)
  have select (T : Tree 1) : ∃ i X, Input n (fork (J (n+1)) tip) T →
      Input n (up (J (n+1))) X ∧ E T (stem X i) ∧ T.n = X.n+i := by
    by_cases h : Input n (fork (J (n+1)) tip) T
    · obtain ⟨i,X,a⟩ := sideStrip T h
      exact ⟨i,X,fun _ => a⟩
    exact ⟨0,T,fun e => (h e).elim⟩
  choose i X view using select
  refine ⟨fun T => stem (g (X T)) (i T),?_,?_⟩
  · intro T h
    obtain ⟨u,_,fee⟩ := view T h
    have a := good _ u
    obtain ⟨p,q⟩ := preserve a.safe a.big (i T)
    refine ⟨p,q,?_⟩
    have cost := a.price
    have pos := (X T).nonempty
    rw [UnaryWarm.jSize] at cost
    rw [stemSize]
    omega
  intro T V t v e
  obtain ⟨s,l,_⟩ := view T t
  obtain ⟨u,r,sz⟩ := view V v
  have a := good _ s
  have b := good _ u
  have le := sideLength a.depth b.ceiling e
  have sub := back _ _ s u (body a.forked e)
  exact ProfileTrees.law.trans l (ProfileTrees.law.trans (stemOrder le sub)
    (TrioNext.reverse r (by rw [stemSize,sz])))

theorem sideCase (hn : 5 ≤ n) : Nonempty (Encoder n (fork (J (n+1)) tip)) := by
  obtain ⟨f,ok,back⟩ := sideCode hn
  refine ⟨f,?_,fun T V _ t _ v e => back T V t v e⟩
  intro T _ h
  obtain ⟨s,b,fee⟩ := ok T h
  exact ⟨s,b,fee.trans (by nlinarith)⟩

#print axioms sideStrip
#print axioms sideLength
#print axioms sideCode
#print axioms sideCase
end TreeThree.AfterSpike
end
