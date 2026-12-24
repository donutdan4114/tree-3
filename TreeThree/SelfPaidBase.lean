import TreeThree.UpperIterFinal
import TreeThree.TenOpening
import TreeThree.QuadPhaseLength

/-! Preserve the previous prefix with its first-coordinate terminal
and distinguish its warm moves from those with terminals on both sides.
Then replay the optimal green forests in the unused region. -/
namespace TreeThree.SelfPaid
open TreeResearch GlobalExchange Upper ExtraCap UpperShift
open NativeBranches (real Enters)
open FundingShapes (Bi leaf B C)
open EJ (Has into hasRoot)
open Small (E)
open UpperGhost (P Y order orderP RepOK)
open T5Wide (Open)
open FriedmanOrderBridge (TREE)

variable {a : Code} (p : Pool a 4) {t s n m : Nat} {x y : Raw}
  {X V : Bi} {T S : Small.Bi} {us vs : List Two}

def Play (t : Nat) (us : List Two) :=
  Legal rel fee t us ∧ ∀ u ∈ us, allowed a (p.tag 3) u

theorem join (h : Play p t us) (k : Play p (t+us.length) vs)
    (sep : ∀ u ∈ us, ∀ v ∈ vs, ¬ rel u v) : Play p t (us++vs) := by
  refine ⟨DecimalExchange.join h.1 k.1 sep,fun w r => ?_⟩
  rcases List.mem_append.mp r with m|m
  · exact h.2 _ m
  exact k.2 _ m

theorem emitRed (h : DGoal.Safe T) : Red (p.emit T) := p.red (DModel.mark h.1.1)

theorem firstPart : ∃ us, Play p 7 us ∧ us.length = UpperShift.count ∧
    ∀ u ∈ us, Red u.1 ∧ (u ∈ warm p ∨ Red u.2) := by
  obtain ⟨xs,ok,all,len⟩ := exactPeak (n:=SafeBound.base) SafeSeed.seed
  obtain ⟨ws,post,sz,each⟩ := blocks p (t:=17) ok all (Nat.le_refl 8) (by decide)
  have both := DecimalExchange.join (warmLeg p) post (by
    intro w m u k e
    obtain ⟨X,j,A,_,rfl⟩ := each u k
    exact warmAvoid p (all _ j) m e.1)
  refine ⟨warm p ++ ws,⟨both,?_⟩,?_,?_⟩
  · intro w k
    rcases List.mem_append.mp k with m|m
    · exact warmGood p m
    obtain ⟨X,j,A,d,rfl⟩ := each w m
    exact pairGood p (all _ j) d
  · rw [List.length_append,warmSize]
    rw [len] at sz
    unfold UpperShift.count
    omega
  intro w k
  rcases List.mem_append.mp k with m|m
  · refine ⟨?_,.inl m⟩
    obtain ⟨i,j,pos,rfl⟩ := warmMem p m
    change Red (rod p i)
    clear k m pos
    induction i with
    | zero => exact .tip _
    | succ _ ih => exact .green (.head _) ih
  obtain ⟨X,j,A,d,rfl⟩ := each w m
  exact ⟨.green (.head _) (emitRed p (all _ j).1),.inr (emitRed p d)⟩

open GreenForests (Forest)
open MarkedNext (box boxClean boxBlue boxOrder boxSize)

noncomputable def boxed (F : Forest) := real (box (leaf B) F.arms)

theorem boxLow (F : Forest) : SafeGrowth.Low (boxed F) := by
  have h := boxClean Eight.cleanB F.green
  have b := boxBlue (leaf B) F.arms
  refine ⟨⟨T5Short.eligible T5.chain b h.1,(T5Short.eligible T5.stars b h.2).2⟩,?_⟩
  intro e
  have sub := (NativeBranches.exact ..).mpr e
  rcases (NativeBranches.constructorLaw ..).mp sub with ⟨bad,_⟩|⟨i,d⟩
  · contradiction
  cases i using Fin.cases with
  | zero =>
    have no : ¬ Enters (EChain.tag 2) (MarkedNext.shield 1 (leaf B)) := by
      intro g
      rcases (NativeBranches.constructorLaw ..).mp g with ⟨bad,_⟩|⟨j,d⟩
      · contradiction
      rw [DiagonalNext.arms] at d
      split at d <;> exact absurd (EChain.mono d) (by decide)
    exact no d
  | succ i => exact F.green i (into (hasRoot _) d)

noncomputable def wide (F : Forest) : Two :=
  (bud (p.emit (boxed F)),green [])

theorem widePlay {fs : List Forest} (h : GreenForests.Play s fs) (room : s+6 ≤ t) :
    Play p t (fs.map (wide p)) := by
  induction fs generalizing s t with
  | nil => exact ⟨trivial,by simp⟩
  | cons F fs ih =>
    have k := ih h.2.2 (t:=t+1) (by omega)
    have low := (boxLow F).1
    rw [List.map_cons]
    refine ⟨⟨?_,?_,k.1⟩,List.forall_mem_cons.mpr ⟨?_,k.2⟩⟩
    · change cost (bud (p.emit (boxed F))) + cost (green []) ≤ _
      have le := small p low
      change cost (p.emit (boxed F)) ≤ (box (leaf B) F.arms).nodes.length at le
      rw [boxSize,show (leaf B).nodes.length = 1 from rfl] at le
      have fit := h.1
      unfold GreenForests.cost at fit
      rw [budCost,show cost (green []) = 1 from by simp [green,cost]]
      omega
    · intro u m e
      obtain ⟨G,g,rfl⟩ := List.mem_map.mp m
      have sub := reflect p low (boxLow G).1 (cancel (protect p low).1 e.1)
      exact h.2.1 G g (boxOrder G.green ((NativeBranches.exact ..).mpr sub))
    exact ⟨(protect p low).bud.good,⟨[_],rfl⟩,(cleanLeaf _ _).good⟩

theorem start : ∃ us, Play p 7 us ∧ us.length = UpperShift.count + GreenForests.value 5 ∧
    ∀ u ∈ us, Red u.1 := by
  obtain ⟨us,ok,len,red⟩ := firstPart p
  obtain ⟨fs,leg,sz⟩ := (GreenForests.spec 5).1
  have after := widePlay p leg (t:=7+us.length) (by have := UpperShift.large; omega)
  refine ⟨_,join p ok after ?_,by rw [List.length_append,List.length_map,sz,len],?_⟩
  · intro u m v n e
    obtain ⟨F,_,rfl⟩ := List.mem_map.mp n
    rcases (red u m).2 with j|j
    · exact warmAvoid p (boxLow F) j e.1
    exact separate j leafValid e.2
  intro u m
  rcases List.mem_append.mp m with k|k
  · exact (red u k).1
  obtain ⟨F,_,rfl⟩ := List.mem_map.mp k
  exact .green (.head _) (emitRed p (boxLow F).1)

#print axioms start
end TreeThree.SelfPaid
