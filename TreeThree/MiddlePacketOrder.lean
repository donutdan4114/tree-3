import TreeThree.MiddlePacketBase

/-! Two copies of the guard rule out dives into the third child.
A three-vertex unary stem distinguishes the two types of outputs. -/
noncomputable section
namespace TreeThree.MiddlePacket
open TreeResearch
open ProfileTrees (E)
open RayShape (node project child up upIn upSize)
open StarWarm (B J noSmall)
open UnaryWarm (bSize jSize cost3)
open GuardPair (fork left right forkSize)
open MixPair (pack packSize double)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open ArmReplay (stem stemSize stemIn stemCancel)
open MarkedCut (top mid Product)
open StarTypes (pad)
variable {k s i j : Nat} {C D W T V W' T' V' P Q Z Z' : Tree 1}
  {x y p q : Trio}

private theorem inChild {n : Nat} {f : Fin n → Tree 1} (e : E (up T) (node f)) :
    ∃ i, E T (f i) := by
  rcases project e with ⟨a,_,h⟩ | ⟨i,h⟩
  · exact ⟨a 0,h 0⟩
  exact ⟨i,ProfileTrees.law.trans (upIn _) h⟩

private theorem missG (h : ¬ E C T) : ¬ E (G k C) T :=
  fun e => h (ProfileTrees.law.trans (left _ _) e)

private theorem shallow (w : ¬ E Z W) (t : ¬ E Z T) :
    ¬ E (up (up (up Z))) (pack Z W (fork Z T)) := by
  intro e
  obtain ⟨i,h⟩ := inChild e
  have lt : ¬ E (up Z) Z := noSmall (by rw [upSize]; omega)
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact lt (ProfileTrees.law.trans (upIn _) h)
  · exact w (ProfileTrees.law.trans (upIn _) (ProfileTrees.law.trans (upIn _) h))
  change E (up (up Z)) (fork Z T) at h
  obtain ⟨i,h⟩ := inChild h
  rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
  · exact lt h
  exact t (ProfileTrees.law.trans (upIn _) h)

theorem Hmiss (hk : 6 ≤ k) (w : top k W) (t : ¬ E C T) :
    ¬ E (R k C) (H k C W T) :=
  shallow (codeG hk w C) (missG t)

private theorem twice (z : E Z T) : E (double Z) (pack Z W T) := by
  apply RayShape.align (f:=![Z,Z]) (g:=![Z,W,T]) ![0,2] (by decide)
  intro i
  rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with rfl|rfl
  · exact ProfileTrees.law.refl _
  exact z

private theorem slots (z : E Z T) (large : Z.n < T.n) (w : ¬ E Z W')
    (miss : ¬ E (double Z) T') (e : E (pack Z W T) (pack Z W' T')) :
    E W W' ∧ E T T' := by
  have tn : ¬ E T Z := noSmall large
  rcases project e with ⟨f,inj,m⟩|⟨i,h⟩
  · have l := m 2
    have two : f 2 = 2 := by
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) (f 2) with a|a|a
      · rw [a] at l; exact (tn l).elim
      · rw [a] at l; exact (w (ProfileTrees.law.trans z l)).elim
      exact a
    have zero : f 0 = 0 := by
      have g := m 0
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) (f 0) with a|a|a
      · exact a
      · rw [a] at g; exact (w g).elim
      exact (inj.ne (by decide : (0:Fin 3) ≠ 2) (a.trans two.symm)).elim
    have one : f 1 = 1 := by
      have a := inj.ne (by decide : (1:Fin 3) ≠ 0)
      have b := inj.ne (by decide : (1:Fin 3) ≠ 2)
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) (f 1) with h|h|h
      · exact (a (h.trans zero.symm)).elim
      · exact h
      exact (b (h.trans two.symm)).elim
    have r := m 1
    rw [one] at r
    rw [two] at l
    exact ⟨r,l⟩
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact (tn (ProfileTrees.law.trans (child ![Z,W,T] 2) h)).elim
  · exact (w (ProfileTrees.law.trans (child ![Z,W,T] 0) h)).elim
  exact (miss (ProfileTrees.law.trans (twice z) h)).elim

theorem Hback (hk : 6 ≤ k) (w : top k W) (w' : top k W') (t' : ¬ E C T')
    (e : E (H k C W T) (H k C W' T')) : E W W' ∧ E T T' := by
  have miss : ¬ E (double (G k C)) (fork (G k C) T') :=
    fun h => missG t' (GuardPair.cancel h)
  obtain ⟨u,v⟩ := slots (left _ _) (by rw [forkSize]; omega) (codeG hk w' _) miss e
  exact ⟨codeBack hk w w' u,GuardPair.cancel v⟩

theorem Kback (hk : 6 ≤ k) (w : top k W) (w' : top k W') (t' : ¬ E D T')
    (v' : ¬ E D V') (e : E (K k D W T V) (K k D W' T' V')) :
    E W W' ∧ ((E T T' ∧ E V V') ∨ (E T V' ∧ E V T')) := by
  have a : ¬ E (G k D) T' := missG t'
  have b : ¬ E (G k D) V' := missG v'
  obtain ⟨u,v⟩ := slots (child ![G k D,T,V] 0) (by change (G k D).n < (pack _ _ _).n; rw [packSize]; omega)
    (codeG hk w' _) (MixPair.exclude a b) e
  exact ⟨codeBack hk w w' u,MixPair.reflect a b v⟩
#print axioms Hmiss
#print axioms Hback
#print axioms Kback
end TreeThree.MiddlePacket
end
