import TreeThree.MiddleSingleBase
import TreeThree.SlotReplay

/-! At the first pair containing the minimum, all later middle arms
avoid its other arm D. This leaves room for a ternary packet guarded by D. -/
noncomputable section
namespace TreeThree.MiddleSingle
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (up upIn upSize)
open StarWarm (B J noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open MarkedCut (mid)
open MiddleCut (Pairs bTop)
open TrioNext (Opt Live)
open ArmReplay (stem stemSize stemIn)
open MixPair (pack packSize)

variable {k s r t i n : Nat} {C D T V W T' V' : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}

def Fill (k : Nat) (D : Tree 1) (x : Trio) :=
  ∃ j, 2 ≤ j ∧ x = line k (stem D j)

theorem Fill.single (hk : 6 ≤ k) (d : mid k D) (h : Fill k D x) : Single k x := by
  obtain ⟨i,_,rfl⟩ := h
  exact lineOK hk (MiddlePacket.stemMid hk d i)

theorem filler (k : Nat) (D : Tree 1) (fit : cost (line k D)+n+1 ≤ r) :
    ∃ us, Play r us ∧ us.length = n ∧ ∀ u ∈ us, Fill k D u ∧ cost u ≤ cost (line k D)+n+1 := by
  induction n generalizing r with
  | zero => exact ⟨[],trivial,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨us,play,len,seen⟩ := ih (r:=r) (by omega)
    let u := line k (stem D (n+2))
    have size : cost u = cost (line k D)+n+2 := by
      rw [show u = line k (stem D (n+2)) from rfl,lineCost,stemSize,lineCost]
      omega
    refine ⟨u::us,⟨by omega,?_,relax play (by omega)⟩,
      by rw [List.length_cons,len],?_⟩
    · intro y m e
      have l := TrioNext.mono e
      have cap := (seen y m).2
      omega
    refine List.forall_mem_cons.mpr ⟨⟨⟨n+2,by omega,rfl⟩,by omega⟩,?_⟩
    intro y m
    exact ⟨(seen y m).1,(seen y m).2.trans (by omega)⟩

private theorem shallow (t : ¬ E D T) (v : ¬ E D V) :
    ¬ E (up (up D)) (pack D T V) := by
  intro e
  have a : ∃ i, E (up D) (![D,T,V] i) := by
    rcases RayShape.project e with ⟨f,_,h⟩|⟨i,h⟩
    · exact ⟨f 0,h 0⟩
    exact ⟨i,ProfileTrees.law.trans (upIn _) h⟩
  obtain ⟨i,h⟩ := a
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact noSmall (by rw [upSize]; omega : D.n < (up D).n) h
  · exact t (ProfileTrees.law.trans (upIn _) h)
  exact v (ProfileTrees.law.trans (upIn _) h)

def Image (k : Nat) (D : Tree 1) (x p : Trio) :=
  ∃ T V, Both x ![B k,T,V] ∧ mid k T ∧ mid k V ∧ ¬ E D T ∧ ¬ E D V ∧
    p = line k (pack D T V)

theorem image (a : Pairs k x) (miss : ¬ Match (line k D) x) :
    ∃ p, Image k D x p := by
  obtain ⟨T,V,g,t,v,_⟩ := a.orient
  refine ⟨_,T,V,g,t,v,?_,?_,rfl⟩
  · intro h
    exact miss (TrioNext.law.trans (MixOrder.either (ProfileTrees.law.refl _)
      (.inr ⟨v.1,h⟩)) g.2)
  intro h
  exact miss (TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) t.1 h) g.2)

theorem Image.price (a : Image k D x p) : cost p ≤ cost x + (k+3+D.n+1) := by
  obtain ⟨T,V,g,_,_,_,_,rfl⟩ := a
  rw [g.price,lineCost,packSize,bSize]
  omega

theorem Image.reflect (hk : 6 ≤ k) (d : mid k D)
    (a : Image k D x p) (b : Image k D y q) (e : Match p q) : Match x y := by
  obtain ⟨T,V,g,_,_,_,_,rfl⟩ := a
  obtain ⟨T',V',g',t,v,m,n,rfl⟩ := b
  have f := lineBack hk (MiddlePacket.packMid hk d t.2 v.2) e
  exact g.wrap g' (ProfileTrees.law.refl _) (MixPair.reflect m n f)

theorem Image.shield (hk : 6 ≤ k) (d : mid k D) (a : Image k D x p) :
    Single k p ∧ ∀ u, Fill k D u → ¬ Match u p := by
  obtain ⟨T,V,g,t,v,m,n,rfl⟩ := a
  have b := MiddlePacket.packMid hk d t.2 v.2
  refine ⟨lineOK hk b,?_⟩
  rintro u ⟨j,lo,rfl⟩ e
  have enter : E (up (up D)) (stem D j) := by
    clear e
    induction j,lo using Nat.le_induction with
    | base => exact ProfileTrees.law.refl _
    | succ _ _ ih => exact ProfileTrees.law.trans ih (upIn _)
  exact shallow m n (ProfileTrees.law.trans enter (lineBack hk b e))

theorem replay (hk : 6 ≤ k) (d : mid k D) (size : cost (line k D) ≤ s)
    (play : Play (s+1) xs) (all : ∀ x ∈ xs, Pairs k x)
    (avoid : ∀ x ∈ xs, ¬ Match (line k D) x) (fit : 2*s+2 ≤ r+(k+3)) :
    ∃ ys, Play r ys ∧ ys.length = xs.length ∧
      ∀ p ∈ ys, Single k p ∧ ∀ u, Fill k D u → ¬ Match u p := by
  rw [lineCost] at size
  have cap : s+1+(k+3+D.n+1) ≤ r := by omega
  obtain ⟨ys,ok,len,seen⟩ := Slot.replay (I:=Image k D)
    (fun h => h.price) (fun h g => Image.reflect hk d h g) play
    (fun x m => image (all x m) (avoid x m)) cap
  refine ⟨_,ok,len,?_⟩
  intro p m
  obtain ⟨_,_,a⟩ := seen p m
  exact a.shield hk d

#print axioms Fill.single
#print axioms filler
#print axioms image
#print axioms Image.price
#print axioms Image.reflect
#print axioms Image.shield
#print axioms replay
end TreeThree.MiddleSingle
end
