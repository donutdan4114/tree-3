import TreeThree.MarkedPay
import TreeThree.DoubleStar
import TreeThree.TrioCutOpt

/-! The residual after the stars has two parts. All the images
below the proposed cut stay in the unmarked part. -/
noncomputable section
namespace TreeThree.MarkedCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush up upIn upSize)
open StarWarm (A B J leaves high fitsA)
open UnaryWarm (aSize bSize jSize Quiet cost3)
open GuardPair (fork left forkSize)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt)
open JointPack (Marked)
open StarSpare (High)
open MixOrder (Both)
variable {k s r : Nat} {C V L T W U : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}

def first (k : Nat) : Trio := ![B k,B k,A k]
def Permit (k : Nat) (x : Trio) := Three x ∧ ¬ Match (first k) x
def Later (k : Nat) (x : Trio) := Permit k x ∧ ¬ Marked k x

theorem allowed (prior : ∀ z ∈ pre, Marked k z) (late : Later k x) :
    TrioNext.Live (Permit k) pre x :=
  ⟨late.1,fun z m e => late.2 ((prior z m).map e)⟩

theorem expand (hk : 6 ≤ k) (x) (ok : Permit k x) (m : ¬ Marked k x) :
    ∃ y, Permit k y ∧ ¬ Marked k y ∧ cost y = cost x+1 ∧ Match x y := by
  unfold Marked at m
  push_neg at m
  obtain ⟨i,a,b⟩ := m
  let y := TagTail.put x i (up (x i))
  have sub : Match x y := by
    have h := Second.putMap x i (upIn (x i))
    rw [Second.putSelf] at h
    exact h
  have avoid : Quiet k (y i) := by
    simpa [y,TagTail.put] using (show Quiet k (x i) from ⟨a,b⟩).up hk
  refine ⟨y,⟨?_,?_⟩,fun h => (h i).elim avoid.1 avoid.2,?_,sub⟩
  · intro j
    by_cases h : j=i
    · subst j
      simp [y,TagTail.put,upSize]
      have := ok.1 i
      omega
    simpa [y,TagTail.put,h] using ok.1 j
  · intro c
    apply ok.2
    obtain ⟨f,inj,g⟩ := c
    refine ⟨f,inj,?_⟩
    intro j
    have h := g j
    by_cases n : f j = i
    · rw [n] at h ⊢
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) j with rfl|rfl|rfl
      · exact (avoid.1 h).elim
      · exact (avoid.1 h).elim
      exact SecondLift.branchDive (by omega : 2 ≤ k+1) (by simpa [y,TagTail.put] using h)
    simpa [y,TagTail.put,n] using h
  have h := TagTail.put_cost (x:=x) (i:=i) (A:=up (x i))
  rw [upSize] at h
  unfold y
  omega

theorem above (hk : 6 ≤ k) (h : High (A k) p) (a : Quiet k (p 0))
    (n : ¬ E (B k) (p 1)) : Later k p := by
  have size : 3 ≤ (A k).n := by rw [aSize]; omega
  refine ⟨⟨fun i => size.trans (ProfileTrees.mono (h i)),?_⟩,
    fun g => (g 0).elim a.1 a.2⟩
  intro e
  obtain ⟨i,j,ne,u,v⟩ := (DoubleStar.two k).map e
  have only (i) (d : E (B k) (p i)) : i = 2 := by
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact (a.1 d).elim
    · exact (n d).elim
    rfl
  exact ne ((only _ u).trans (only _ v).symm)

def fill (T U W : Tree 1) : Trio := ![T,U,fork U W]

theorem fillBack {W' : Tree 1} (h : Match (fill T U W) (fill T U W')) : E W W' := by
  have put (V) : fill T U V = TagTail.put ![T,U,U] 2 (fork U V) := by
    funext i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  rw [put,put] at h
  exact GuardPair.cancel (Second.putCancel h)

theorem filler (large : 2*Trio.initial ≤ s) (t : E (A k) T) (u : E (A k) U)
    (fit : s/3+(T.n+2*U.n+1) ≤ r) :
    ∃ ws, Play r ws ∧ 2^(1000*s) ≤ ws.length ∧
      ∀ x ∈ ws, High (A k) x ∧ ∃ W, x = fill T U W := by
  obtain ⟨us,play,len⟩ := MarkedPay.big large
  refine ⟨us.map (fill T U),StarWarm.mapped (f:=fill T U) (fun h => fillBack h) ?_
    play fit,by rwa [List.length_map],?_⟩
  · intro w
    rw [fill,cost3,forkSize]
    omega
  intro x m
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
  refine ⟨?_,w,rfl⟩
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact t
  · exact u
  exact ProfileTrees.law.trans u (left _ _)

#print axioms allowed
#print axioms expand
#print axioms above
#print axioms fillBack
#print axioms filler
end TreeThree.MarkedCut
end
