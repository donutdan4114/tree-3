import TreeThree.TagTailWide
import TreeThree.RayShape

/-! After the one-third cutoff the entire suffix length is given by counts,
including the moves with one long arm and the all-small moves. -/
namespace TreeThree.TagTail
open TreeResearch TrioNext
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three pair triple)
open Profile (Present)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail : List Trio} {t s b k : Nat} {P : Trio → Prop}
variable {i j : Fin 3} {A B : Tree 1}


/-- Every survivor meeting the current allowance has a unique large arm.
A single layer determines its shape and all the small components. -/
theorem classify (r : Rule P b) (thin : Thin k (Live P pre)) (lo : b+2 ≤ k)
    (narrow : ¬ Wide 4 x) (p : Live P pre x) (m : k+2 ≤ cost x) :
    ∃ i kind, 4 ≤ (x i).n ∧ E (x i) (RayShape.ray kind (x i).n) ∧
      Live P pre (put x i (RayShape.ray kind (k+3-b))) ∧
      cost (put x i (RayShape.ray kind (k+3-b))) = k := by
  have b0 := r.minCost
  obtain ⟨i,big⟩ : Tall 4 x := by
    by_contra no
    have a := notTall no 0
    have c := notTall no 1
    have d := notTall no 2
    unfold cost at m
    omega
  have bl := r.low
  have eq := r.size p.1 narrow big
  obtain ⟨kind,e⟩ := RayShape.rigid (by omega : 3 ≤ k+3-b) (by omega : k+3-b+2 ≤ (x i).n)
    (oneShape r p narrow big (by omega) thin)
  have d := reverse e (RayShape.size kind (by omega)).symm
  exact ⟨i,kind,big,e,put_layer r p narrow big (by omega)
    (RayShape.size kind (by omega : 1 ≤ k+3-b))
    (ProfileTrees.law.trans (RayShape.mono kind (by omega) (by omega)) d)⟩

/-- The two long arms have the same kind by the common intermediate layer.
Any pruning of the first fits in the second as soon as its cost permits it. -/
theorem lock (r : Rule P b) (thin : Thin k (Live P pre)) (lo : b+2 ≤ k) (hi : k+2 ≤ s) :
    Locked s (Live P pre) := by
  intro x y z a c d hx hy zx le
  have bl := r.low
  have noX := thin.narrow r lo a (hi.trans hx)
  have noY := thin.narrow r lo c (hi.trans hy)
  obtain ⟨i,u,bi,ex,px,sx⟩ := classify r thin lo noX a (hi.trans hx)
  obtain ⟨j,v,bj,ey,py,sy⟩ := classify r thin lo noY c (hi.trans hy)
  have big : 4 ≤ (RayShape.ray u (k+3-b)).n := by
    rw [RayShape.size _ (by omega)]
    omega
  obtain ⟨e,f,inj,eq,small⟩ := put_match noY bj big (thin px py sx sy)
  have same := RayShape.kindEq (by omega) e
  subst v
  obtain ⟨g,t,sub⟩ := zx
  refine ⟨f ∘ g,inj.comp t,?_⟩
  intro l
  by_cases h : g l = i
  · rw [Function.comp_apply,h,eq]
    have z0 := sub l
    rw [h] at z0
    have z1 := RayShape.below (ProfileTrees.law.trans z0 ex)
    have z2 := r.arm d.1 l
    have y1 := r.size c.1 noY bj
    have y2 := reverse ey (RayShape.size u (by omega)).symm
    exact ProfileTrees.law.trans z1 (ProfileTrees.law.trans
      (RayShape.mono u (z l).nonempty (by omega)) y2)
  exact ProfileTrees.law.trans (sub l) (small (g l) h)

/-- Only one intermediate rank needs to be checked. No total length
is used in this criterion. The prefix may be any history. -/
theorem localCount (r : Rule P b) (opt : Opt s (Live P pre) tail)
    (lo : b+2 ≤ k) (hi : k+2 ≤ s) (thin : Thin k (Live P pre)) :
    Formula s (Live P pre) tail.length :=
  counted (lock r thin lo hi) (hits r.prune (by omega)) opt

theorem byClock (r : Rule P b) (opt : Opt s (Live P pre) tail)
    (clock : tail.length + 2*b+2 < 2*s) : Locked s (Live P pre) := by
  intro x y z a c d u v e le
  obtain ⟨k,lo,hi,thin⟩ := layer r.prune opt clock a u
  exact lock r thin lo hi a c d u v e le

theorem oneThird (r : Rule P b) (opt : Opt t P (pre++tail))
    (clock : (pre++tail).length + 2*b+2 < 2*t+3*pre.length) :
    Formula (t+pre.length) (Live P pre) tail.length := by
  rw [List.length_append] at clock
  exact counted (byClock r opt.suffix (by omega)) (hits r.prune (by omega)) opt.suffix

theorem pairCount (play : Play t (pre++tail)) (a : ∀ x ∈ pre++tail, Pair x)
    (len : (pre++tail).length = pair t)
    (clock : pair t + 16 < 2*t+3*pre.length) :
    Formula (t+pre.length) (Live Pair pre) tail.length :=
  oneThird (b:=7) (.inl ⟨rfl,rfl⟩) (ofMaximum (TrioMore.pairSpec t) play a len)
    (by rw [len]; exact clock)

theorem tripleCount (play : Play t (pre++tail)) (a : ∀ x ∈ pre++tail, Three x)
    (len : (pre++tail).length = triple t)
    (clock : triple t + 20 < 2*t+3*pre.length) :
    Formula (t+pre.length) (Live Three pre) tail.length :=
  oneThird (b:=9) (.inr ⟨rfl,rfl⟩) (ofMaximum (TrioMore.tripleSpec t) play a len)
    (by rw [len]; exact clock)

theorem actual (play : Play Trio.initial (pre++tail)) (a : ∀ x ∈ pre++tail, Three x)
    (len : (pre++tail).length = triple Trio.initial)
    (clock : triple Trio.initial < 3*pre.length + 1688849860263914) :
    Formula (Trio.initial+pre.length) (Live Three pre) tail.length :=
  tripleCount play a len (by unfold Trio.initial at *; omega)

#print axioms classify
#print axioms lock
#print axioms localCount
#print axioms byClock
#print axioms oneThird
#print axioms pairCount
#print axioms tripleCount
#print axioms actual
end TreeThree.TagTail
