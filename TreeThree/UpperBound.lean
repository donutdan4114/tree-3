import TreeThree.UpperOrder

/-!
An arithmetic recursion for the upper bound. Each component of a sum,
product or multiset receives the full budget n. A tree of budget n+1
spends one at its root, so n suffices for each child and the label.
The forest hidden after a failed match always uses a multiset, including
when its original arity was fixed.
-/
namespace TreeThree.Upper

/-- All lists with at most n entries chosen from xs. -/
def picks (xs : List Code) : Nat → List (List Code)
  | 0 => [[]]
  | n+1 => [] :: xs.flatMap (fun x => (picks xs n).map (x :: ·))

theorem mem_picks {xs vs : List Code} {n : Nat} :
    vs ∈ picks xs n ↔ vs.length ≤ n ∧ ∀ v ∈ vs, v ∈ xs := by
  induction n generalizing vs with
  | zero => cases vs <;> simp [picks]
  | succ n ih =>
    cases vs with
    | nil => simp [picks]
    | cons v vs =>
      simp only [picks,List.mem_cons,List.mem_flatMap,List.mem_map,List.cons.injEq,
        List.length_cons,Nat.succ_le_succ_iff,List.forall_mem_cons]
      constructor
      · rintro (bad|⟨x,hx,ys,hy,rfl,rfl⟩)
        · contradiction
        · exact ⟨(ih.mp hy).1,fun z h => h.elim (fun e => e.symm ▸ hx) ((ih.mp hy).2 z)⟩
      · rintro ⟨len,h⟩
        exact Or.inr ⟨v,h v (.inl rfl),vs,ih.mpr ⟨len,fun z hz => h z (.inr hz)⟩,rfl,rfl⟩

/-- If the first forbidden item finds a match, keep the matched item
and continue in the right summand. Otherwise every item avoids it. -/
def bagCover (a : Code) : List Code → Code
  | [] => .empty
  | v::vs => .sum (.bag v) (.prod a (bagCover a vs))

/-- Add the class of nodes retaining i children after failure at i+1. -/
def fillAt (a : Code) (xs vs : List Code) (i : Nat) : Code :=
  let old := xs[i]?.getD .empty
  match vs[i]? with
  | none => old
  | some v => .sum old (.prod a (.bag v))

def fill (a : Code) (xs vs : List Code) : List Code :=
  (List.range (max xs.length vs.length)).map (fillAt a xs vs)

@[simp] theorem length_fill (a : Code) (xs vs : List Code) :
    (fill a xs vs).length = max xs.length vs.length := by simp [fill]

theorem get_fill (a : Code) (xs vs : List Code) (i : Nat)
    (lt : i < max xs.length vs.length) :
    (fill a xs vs)[i]? = some (fillAt a xs vs i) := by
  simp [fill,List.getElem?_range lt]

theorem get_fill_new {a v : Code} {xs vs : List Code} {i : Nat} (hv : vs[i]? = some v) :
    (fill a xs vs)[i]? = some (.sum (xs[i]?.getD .empty) (.prod a (.bag v))) := by
  have := (List.getElem?_eq_some_iff.mp hv).choose
  rw [get_fill _ _ _ _ (by omega)]
  simp [fillAt,hv]

theorem get_fill_old {a x : Code} {xs vs : List Code} {i : Nat}
    (hx : xs[i]? = some x) (hv : vs[i]? = none) :
    (fill a xs vs)[i]? = some x := by
  have := (List.getElem?_eq_some_iff.mp hx).choose
  rw [get_fill _ _ _ _ (by omega)]
  simp [fillAt,hx,hv]

private def splits : List Code → List (List Code × Code × List Code)
  | [] => []
  | x::xs => ([],x,xs) :: (splits xs).map (fun (lo,b,hi) => (x::lo,b,hi))

private theorem mem_splits {xs lo hi : List Code} {b : Code} :
    (lo,b,hi) ∈ splits xs ↔ xs = lo ++ b::hi := by
  induction xs generalizing lo with
  | nil => cases lo <;> simp [splits]
  | cons x xs ih =>
    cases lo with
    | nil => simp [splits,eq_comm]
    | cons y lo =>
      simp only [splits,List.mem_cons,List.mem_map,List.cons_append,List.cons.injEq]
      constructor
      · rintro (bad|⟨⟨us,c,ws⟩,mem,eq⟩)
        · simp at bad
        · simp only [Prod.mk.injEq,List.cons.injEq] at eq
          rcases eq with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
          exact ⟨rfl,ih.mp mem⟩
      · rintro ⟨rfl,h⟩
        exact Or.inr ⟨(lo,b,hi),ih.mpr h,rfl⟩

private def treeCuts (a : Code) (xs vs : List Code) (res : Code → List Code) : List Code :=
  (res a).map (fun c => .tree c (fill a xs vs)) ++
    (splits xs).flatMap (fun (lo,b,hi) =>
      if vs.length = lo.length then
        (res b).map (fun c => .tree a (fill b lo vs ++ c::hi))
      else [])

/-- Finite families of residual codes, computed without inspecting any
tree values or testing any embeddings. -/
def R : Code → Nat → List Code
  | .empty, _ => []
  | .unit, _ => [.empty]
  | .sum a b, n => (R a n).map (.sum · b) ++ (R b n).map (.sum a ·)
  | .prod a b, n => (R a n).flatMap (fun x =>
      (R b n).map (fun y => .sum (.prod x b) (.prod a y)))
  | .bag a, n => (picks (R a n) n).map (bagCover a)
  | .tree _ _, 0 => []
  | .tree a xs, n+1 =>
    (picks (R (.tree a xs) n) n).flatMap (fun vs => treeCuts a xs vs (fun b => R b n))
termination_by p n => (n, sizeOf p)
decreasing_by all_goals simp_wf <;> omega

theorem mem_unit (n : Nat) : Code.empty ∈ R .unit n := by simp [R]

theorem mem_sumLeft {a b c : Code} {n : Nat} (h : c ∈ R a n) :
    Code.sum c b ∈ R (.sum a b) n := by
  rw [R]
  exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem h))

theorem mem_sumRight {a b c : Code} {n : Nat} (h : c ∈ R b n) :
    Code.sum a c ∈ R (.sum a b) n := by
  rw [R]
  exact List.mem_append.mpr (Or.inr (List.mem_map_of_mem h))

theorem mem_prod {a b x y : Code} {n : Nat} (hx : x ∈ R a n) (hy : y ∈ R b n) :
    Code.sum (.prod x b) (.prod a y) ∈ R (.prod a b) n := by
  rw [R]
  exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem mem_bag {a : Code} {vs : List Code} {n : Nat}
    (len : vs.length ≤ n) (all : ∀ v ∈ vs, v ∈ R a n) :
    bagCover a vs ∈ R (.bag a) n := by
  rw [R]
  exact List.mem_map_of_mem (mem_picks.mpr ⟨len,all⟩)

theorem mem_treeStar {a c : Code} {xs vs : List Code} {n : Nat}
    (label : c ∈ R a n) (len : vs.length ≤ n) (all : ∀ v ∈ vs, v ∈ R (.tree a xs) n) :
    Code.tree c (fill a xs vs) ∈ R (.tree a xs) (n+1) := by
  rw [R]
  refine List.mem_flatMap.mpr ⟨vs,mem_picks.mpr ⟨len,all⟩,?_⟩
  exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨c,label,rfl⟩))

theorem mem_treeSlot {a b c : Code} {lo hi vs : List Code} {n : Nat}
    (label : c ∈ R b n) (len : vs.length ≤ n) (arity : vs.length = lo.length)
    (all : ∀ v ∈ vs, v ∈ R (.tree a (lo ++ b::hi)) n) :
    Code.tree a (fill b lo vs ++ c::hi) ∈ R (.tree a (lo ++ b::hi)) (n+1) := by
  rw [R]
  refine List.mem_flatMap.mpr ⟨vs,mem_picks.mpr ⟨len,all⟩,?_⟩
  refine List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨(lo,b,hi),mem_splits.mpr rfl,?_⟩))
  dsimp only
  rw [if_pos arity]
  exact List.mem_map.mpr ⟨c,label,rfl⟩

theorem Lt.ofSum {p x y : Code} (r : 2 < p.rank) (a : Lt x p) (b : Lt y p) :
    Lt (.sum x y) p := by
  refine .lower r ?_
  simpa [Code.args] using And.intro a b

theorem Lt.ofProd {p x y : Code} (r : 3 < p.rank) (a : Lt x p) (b : Lt y p) :
    Lt (.prod x y) p := by
  refine .lower r ?_
  simpa [Code.args] using And.intro a b

theorem Lt.ofBag {p x : Code} (r : 4 < p.rank) (a : Lt x p) : Lt (.bag x) p := by
  refine .lower r ?_
  simpa [Code.args] using a

theorem Lt.ofEmpty {p : Code} (r : 0 < p.rank) : Lt .empty p :=
  .lower r (by simp [Code.args])

theorem bagCover_lt {a : Code} {vs : List Code} (all : ∀ v ∈ vs, Lt v a) :
    Lt (bagCover a vs) (.bag a) := by
  induction vs with
  | nil => exact .ofEmpty (by simp [Code.rank])
  | cons v vs ih =>
    rw [bagCover]
    apply Lt.ofSum (by simp [Code.rank]) (.bag (all v (by simp)))
    exact .ofProd (by simp [Code.rank]) (.child (by simp [Code.args]))
      (ih (fun w hw => all w (List.mem_cons_of_mem v hw)))

theorem fill_lt {p a : Code} {xs vs : List Code} (r : 4 < p.rank) (label : Lt a p)
    (old : ∀ x ∈ xs, Lt x p) (new : ∀ v ∈ vs, Lt v p) :
    ∀ z ∈ fill a xs vs, Lt z p := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  have entry : Lt (xs[i]?.getD .empty) p := by
    cases h : xs[i]? with
    | none => exact .ofEmpty (by omega)
    | some x => exact old x (List.mem_of_getElem? h)
  unfold fillAt
  cases h : vs[i]? with
  | none => exact entry
  | some v =>
    exact .ofSum (by omega) entry (.ofProd (by omega) label
      (.ofBag r (new v (List.mem_of_getElem? h))))

private theorem treeCuts_lt {a : Code} {xs vs : List Code} {res : Code → List Code}
    (children : ∀ v ∈ vs, Lt v (.tree a xs))
    (labels : ∀ b c, c ∈ res b → Lt c b) :
    ∀ q ∈ treeCuts a xs vs res, Lt q (.tree a xs) := by
  intro q mem
  rcases List.mem_append.mp mem with h|h
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    apply Lt.treeStar (labels a c hc)
    exact fill_lt (by simp [Code.rank]) (.child (by simp [Code.args]))
      (fun x hx => .child (by simp [Code.args,hx])) children
  · obtain ⟨⟨lo,b,hi⟩,split,cut⟩ := List.mem_flatMap.mp h
    obtain rfl := mem_splits.mp split
    dsimp only at cut
    split at cut
    · rename_i len
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp cut
      apply Lt.treeSlot (labels b c hc) (by simp [len])
      exact fill_lt (by simp [Code.rank]) (.child (by simp [Code.args]))
        (fun x hx => .child (by simp [Code.args,hx])) children
    · contradiction

theorem R_lt {p q : Code} {n : Nat} (mem : q ∈ R p n) : Lt q p := by
  cases hp : p <;> rw [hp] at mem
  case empty => simp [R] at mem
  case unit => simp [R] at mem; subst q; exact .ofEmpty (by decide)
  case sum a b =>
    rw [R] at mem
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact .sumLeft (R_lt hc)
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact .sumRight (R_lt hc)
  case prod a b =>
    rw [R] at mem
    obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    exact .ofSum (by simp [Code.rank]) (.prodLeft (R_lt hx)) (.prodRight (R_lt hy))
  case bag a =>
    rw [R] at mem
    obtain ⟨vs,ok,rfl⟩ := List.mem_map.mp mem
    exact bagCover_lt (fun v hv => R_lt ((mem_picks.mp ok).2 v hv))
  case tree a xs =>
    cases hn : n <;> rw [hn] at mem
    case zero => simp [R] at mem
    case succ n =>
      rw [R] at mem
      obtain ⟨vs,ok,cut⟩ := List.mem_flatMap.mp mem
      exact treeCuts_lt (fun v hv => R_lt ((mem_picks.mp ok).2 v hv))
        (fun _ _ h => R_lt h) q cut
termination_by (n, sizeOf p)
decreasing_by
  all_goals try rw [hp]
  all_goals try rw [hn]
  all_goals simp_wf <;> omega

local instance : WellFoundedRelation Code := ⟨Lt,wf⟩

/-- Upper endpoint, including the first unused turn. -/
def B (p : Code) (n : Nat) : Nat :=
  ((R p n).attach.map (fun q => B q.val (n+1))).foldl max n
termination_by p
decreasing_by exact R_lt q.property

private theorem fold_base (xs : List Nat) (n : Nat) : n ≤ xs.foldl max n := by
  induction xs generalizing n with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih (max n x))

private theorem fold_mem {x : Nat} {xs : List Nat} (mem : x ∈ xs) (n : Nat) :
    x ≤ xs.foldl max n := by
  induction xs generalizing n with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · exact Nat.le_trans (Nat.le_max_right _ _) (fold_base _ _)
    · exact ih h _

theorem B_base (p : Code) (n : Nat) : n ≤ B p n := by
  rw [B]
  exact fold_base _ _

theorem B_step {p q : Code} {n : Nat} (mem : q ∈ R p n) :
    B q (n+1) ≤ B p n := by
  rw [B.eq_def p n]
  apply fold_mem
  exact List.mem_map.mpr ⟨⟨q,mem⟩,List.mem_attach _ _,rfl⟩

theorem B_le_iff {p : Code} {n k : Nat} :
    B p n ≤ k ↔ n ≤ k ∧ ∀ q ∈ R p n, B q (n+1) ≤ k := by
  constructor
  · intro h
    exact ⟨Nat.le_trans (B_base ..) h, fun _ m => Nat.le_trans (B_step m) h⟩
  · rintro ⟨start,steps⟩
    have fold (xs : List Nat) (all : ∀ x ∈ xs, x ≤ k) (m : Nat) (le : m ≤ k) :
        xs.foldl max m ≤ k := by
      induction xs generalizing m with
      | nil => exact le
      | cons x xs ih =>
        apply ih (fun y h => all y (List.mem_cons_of_mem _ h))
        have := all x (by simp)
        omega
    rw [B.eq_def p n]
    apply fold _ _ n start
    intro x mem
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    exact steps q.val q.property

/-- Once deleting the first move realizes one of the listed residuals,
the endpoint of every such play is bounded by B. -/
theorem B_upper (play : Code → Nat → Nat → Prop)
    (step : ∀ p n k, play p n (k+1) → ∃ q ∈ R p n, play q (n+1) k)
    {p : Code} {n k : Nat} (h : play p n k) : n+k ≤ B p n := by
  induction k generalizing p n with
  | zero => exact B_base p n
  | succ k ih =>
    obtain ⟨q,mem,next⟩ := step p n k h
    have := Nat.le_trans (ih next) (B_step mem)
    omega

/-- Unlabelled trees and the candidate expression for the turn-3 suffix. -/
def U : Code := .tree .unit []
def D : Code := .tree .unit [.bag U]
def ceiling : Nat := B D 3

#guard B .empty 7 == 7
#guard B .unit 7 == 8
#guard B (.bag .unit) 1 == 3
#guard B U 1 == 2

#print axioms R_lt
#print axioms B_upper

end TreeThree.Upper

