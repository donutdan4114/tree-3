import TreeThree.TagTailClose

/-! If the unique surviving high-cost family extends arbitrarily far,
every optimum takes all its delay first. The rest has one prescribed
shape at each cost in strict descending order. -/
namespace TreeThree.TagTail
open TreeResearch TrioNext
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three pair triple)
open Profile (Present)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail : List Trio} {t s b k : Nat} {P : Trio → Prop}
variable {i j : Fin 3} {A B : Tree 1}

open scoped Classical

theorem reverseMatch (e : Match x y) (eq : cost x = cost y) : Match y x := by
  obtain ⟨f,inj,h⟩ := e
  let p := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  have m : (∑ i, (x i).n) = ∑ i, (y (p i)).n := by
    rw [Equiv.sum_comp p (fun i => (y i).n)]
    simpa [Fin.sum_univ_succ,cost,Nat.add_assoc] using eq
  have sizes : ∀ i, (x i).n = (y (p i)).n := by
    rw [Finset.sum_eq_sum_iff_of_le (g:=fun i => (y (p i)).n)
      (fun i _ => ProfileTrees.mono (h i))] at m
    exact fun i => m i (Finset.mem_univ _)
  refine ⟨p.symm,p.symm.injective,?_⟩
  intro l
  obtain ⟨i,rfl⟩ := p.surjective l
  rw [p.symm_apply_apply]
  exact reverse (h i) (sizes i)

theorem Rule.floor (r : Rule P b) (a : P x) : b ≤ cost x := by
  have := roomTotal r a
  omega

theorem restrictRay {kind : Bool} {n : Nat} (r : Rule P b) (a : P y)
    (sub : Match y x) (ray : E (x i) (RayShape.ray kind (x i).n))
    (le : cost y ≤ n) :
    Match y (put x i (RayShape.ray kind (n+3-b))) := by
  obtain ⟨f,inj,h⟩ := sub
  refine ⟨f,inj,?_⟩
  intro j
  by_cases eq : f j = i
  · have e := h j
    rw [eq] at e
    have small := r.arm a j
    rw [put,if_pos eq]
    exact ProfileTrees.law.trans (RayShape.below (ProfileTrees.law.trans e ray))
      (RayShape.mono kind (y j).nonempty (by omega))
  simpa [put,eq] using h j

theorem segment (r : Rule P b) (thin : Thin k (Live P pre)) (lo : b+2 ≤ k)
    (a : Live P pre x) (big : k+2 ≤ cost x) (u : P y) (v : P z)
    (e : Match y x) (f : Match z x) (le : cost y ≤ cost z) : Match y z := by
  have no := thin.narrow r lo a big
  obtain ⟨i,kind,bi,ray,_⟩ := classify r thin lo no a big
  have h := r.size a.1 no bi
  have bl := r.floor v
  refine law.trans (restrictRay r u e ray le)
    (reverseMatch (restrictRay r v f ray le_rfl) ?_)
  have m := put_cost (x:=x) (i:=i) (A:=RayShape.ray kind (cost z+3-b))
  rw [RayShape.size _ (by omega)] at m
  omega

theorem under (lock : Locked s P) (a : P x) (h : s ≤ cost x)
    (p : P y) (fit : cost y ≤ cost x) (no : ¬ Spare s P y) : Match y x := by
  by_cases high : s ≤ cost y
  · exact lock p a p high h (law.refl _) fit
  by_contra miss
  exact no ⟨Nat.lt_of_not_ge high,fun z m j e => miss (lock m a p j.ge h e fit)⟩

/-- 'out' comprises every available delay. At every cost on 'ray', any
non-spare of the same cost has the same shape as the played move. -/
def Ordered (s b : Nat) (P : Trio → Prop) (xs : List Trio) :=
  ∃ out ray, xs = out ++ ray ∧ out.length = delay s P xs ∧
    (∀ x ∈ out, Spare s P x) ∧ (∀ x ∈ ray, ¬ Spare s P x) ∧
    (∀ x ∈ ray, ∀ y, P y → ¬ Spare s P y → (Match y x ↔ cost y ≤ cost x)) ∧
    ray.map cost = (List.range' b (s + out.length + 1 - b)).reverse

private theorem decreasing (h : Play s xs)
    (cmp : ∀ x ∈ xs, ∀ y ∈ xs, cost y ≤ cost x → Match y x) :
    (xs.map cost).Sorted (· > ·) := by
  induction xs generalizing s with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [List.map_cons,List.Sorted,List.pairwise_cons]
    refine ⟨?_,ih h.2.2 (fun u a v c => cmp u (.tail x a) v (.tail x c))⟩
    intro n m
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact Nat.lt_of_not_ge (fun e => h.2.1 y l (cmp y (.tail x l) x (.head xs) e))

theorem delayFirst (lock : Locked s P) (opt : Opt s P (pre++tail))
    (m : x ∈ tail) (first : cost x ≤ s+pre.length)
    (full : cost x = s + delay s P (pre++tail)) :
    pre.length = delay s P (pre++tail) ∧
    (∀ y ∈ pre, Spare s P y) ∧ (∀ y ∈ tail, ¬ Spare s P y) := by
  have sp (y) (n : y ∈ pre) : Spare s P y := by
    by_contra no
    have le := bound lock opt (List.mem_append_left tail n)
    exact (GlobalExchange.splitLegal opt.1).2.2 _ n _ m (under lock
      (opt.2.1 x (List.mem_append_right _ m)) (by omega)
      (opt.2.1 y (List.mem_append_left _ n)) (by omega) no)
  have c : delay s P pre = pre.length := List.countP_eq_length.mpr
    (fun _ n => decide_eq_true (sp _ n))
  have eq : delay s P (pre++tail) = pre.length + delay s P tail := by
    unfold delay at *
    rw [List.countP_append,c]
  have d : delay s P tail = 0 := by omega
  exact ⟨by omega,sp,fun y n e => List.countP_eq_zero.mp d y n (decide_eq_true e)⟩

theorem descending (r : Rule P b) (thin : Thin k (Live P pre))
    (lo : b+2 ≤ k) (hi : k+2 ≤ s) (opt : Opt s (Live P pre) xs)
    (extend : ∀ j, s ≤ j → ∃ x, Live P pre x ∧ cost x = j) :
    Ordered s b (Live P pre) xs := by
  have lk := lock r thin lo hi
  have hit : Hits s (Live P pre) := hits r.prune (by omega)
  obtain ⟨u,p,e⟩ := extend (s + delay s (Live P pre) xs) (Nat.le_add_right ..)
  obtain ⟨x,m,ex,xe⟩ := complete lk hit opt p e.le
  have top := ((mono xe).antisymm (mono ex)).trans e
  obtain ⟨out,rest,rfl⟩ := List.mem_iff_append.mp m
  let ray := x::rest
  have start : Play (s+out.length) ray := (GlobalExchange.splitLegal opt.1).2.1
  obtain ⟨d,f,g⟩ := delayFirst (tail:=ray) lk opt (.head _) start.1 top
  have charge : cost x = s + out.length := by rw [d]; exact top
  have ok (z) (a : z ∈ ray) := opt.2.1 z (List.mem_append_right out a)
  have big : s ≤ cost x := by omega
  have xp := ok x (.head _)
  have cap (z) (a : z ∈ ray) : cost z ≤ cost x := by
    rw [top]
    exact bound lk opt (List.mem_append_right out a)
  have cmp (z) (a : z ∈ ray) (y) (allowed : Live P pre y) (no : ¬ Spare s (Live P pre) y) :
      Match y z ↔ cost y ≤ cost z := by
    refine ⟨mono,fun l => ?_⟩
    exact segment r thin lo xp (hi.trans big) allowed.1 (ok _ a).1
      (under lk xp big allowed (l.trans (cap _ a)) no)
      (under lk xp big (ok _ a) (cap _ a) (g _ a)) l
  refine ⟨out,ray,rfl,d,f,g,cmp,?_⟩
  have sort := decreasing start (fun _ a _ n => (cmp _ a _ (ok _ n) (g _ n)).mpr)
  apply sort.eq_of_mem_iff (List.pairwise_reverse.mpr (List.pairwise_lt_range' 1))
  intro n
  rw [List.mem_reverse,List.mem_range'_1]
  constructor
  · intro m
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
    exact ⟨r.floor (ok _ h).1,by have := cap y h; omega⟩
  rintro ⟨low,small⟩
  obtain ⟨y,a,u,e⟩ := r.prune.between xp.1 low (by omega : n ≤ cost x)
  have live : Live P pre y := ⟨a,fun z m l => xp.2 z m (law.trans l e)⟩
  obtain ⟨z,h,yz,zy⟩ := opt.maxed.downward law mono live (List.mem_append_right out
    (show x ∈ ray from .head _)) e
  have tailMem : z ∈ ray := by
    rcases List.mem_append.mp h with n|n
    · exact (avoid lk hit (opt.2.1 _ h) (f z n) xp big (law.trans zy e)).elim
    exact n
  exact List.mem_map.mpr ⟨z,tailMem,((mono zy).antisymm (mono yz)).trans u⟩

theorem forced (r : Rule P b) (opt : Opt s (Live P pre) xs)
    (clock : xs.length + 2*b+2 < 2*s)
    (extend : ∀ j, s ≤ j → ∃ x, Live P pre x ∧ cost x = j) :
    Ordered s b (Live P pre) xs := by
  obtain ⟨x,p,e⟩ := extend s le_rfl
  obtain ⟨k,lo,hi,thin⟩ := layer r.prune opt clock p e.ge
  exact descending r thin lo hi opt extend

#print axioms segment
#print axioms delayFirst
#print axioms descending
#print axioms forced
end TreeThree.TagTail
