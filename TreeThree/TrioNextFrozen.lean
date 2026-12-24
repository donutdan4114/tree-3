import TreeThree.TrioNextBase

/-! The final portion of every optimum has no further budget constraints.
Only the order on a finite set of remaining shapes matters. -/
namespace TreeThree.TrioNext
open TreeResearch GlobalExchange
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three pair triple)
open Profile (Present)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail ys : List Trio} {t b k n j r : Nat} {P : Trio → Prop}

theorem ranks (pr : Prunable P b) (opt : Opt t P (pre++tail))
    (h : Live P pre x) (size : k ≤ cost x)
    (use : k ≤ t + pre.length ∨ x ∈ tail) :
    k + 1 ≤ tail.length + b := by
  let d := k + 1 - b
  have select (i : Fin d) : ∃ y, P y ∧ cost y = b+i.val ∧ Match y x :=
    pr.between h.1 (by omega) (by omega)
  choose f fs using select
  have m (i) : Live P pre (f i) :=
    ⟨(fs i).1,fun z q e => h.2 z q (law.trans e (fs i).2.2)⟩
  have hits (i) : Present Match tail (f i) := by
    rcases use with small|mem
    · exact opt.suffix.maxed.initial law (m i) (by rw [(fs i).2.1]; omega)
    exact opt.suffix.maxed.downward law mono (m i) mem (fs i).2.2
  have bound := count f hits (by
    intro i j l r
    have a := mono l
    have c := mono r
    rw [(fs i).2.1,(fs j).2.1] at a c
    exact Fin.ext (by omega))
  rw [Fintype.card_fin] at bound
  omega

/-- On the move at zero-based position i the cost is at most
min(t+i, N+b−1−i), where N is the length of a longest play. -/
theorem descending (pr : Prunable P b) (opt : Opt t P (pre++x::tail)) :
    cost x ≤ t + pre.length ∧ cost x ≤ tail.length + b := by
  have h := ranks pr opt (opt.suffix.2.1 x (.head _)) le_rfl (.inr (.head _))
  exact ⟨opt.suffix.1.1,by simp only [List.length_cons] at h; omega⟩

/-- A context-independent cap on the size of any selected move. -/
theorem globalCap (pr : Prunable P b) (opt : Opt t P xs) (mem : x ∈ xs) :
    2 * cost x + 1 ≤ t + xs.length + b := by
  obtain ⟨pre,tail,rfl⟩ := List.mem_iff_append.mp mem
  have h := descending pr opt
  simp only [List.length_append,List.length_cons]
  omega

/-- The absence of a full-size alternative is a local certificate
that no oversized alternative exists either. -/
def Closed (t : Nat) (P : Trio → Prop) (pre : List Trio) :=
  ∀ x, Live P pre x → cost x ≠ t + pre.length

theorem closed (pr : Prunable P b) (opt : Opt t P (pre++tail))
    (half : tail.length + b ≤ t + pre.length) : Closed t P pre := by
  intro x h eq
  have := ranks pr opt h eq.ge (.inl le_rfl)
  omega

theorem Closed.small (h : Closed t P pre) (pr : Prunable P b) (big : b ≤ t+pre.length)
    (m : Live P pre x) : cost x < t+pre.length := by
  by_contra! above
  obtain ⟨y,a,n,e⟩ := pr.between m.1 big above
  exact h y ⟨a,fun z l f => m.2 z l (law.trans f e)⟩ n

/-- A shape is determined by its principal ideal. -/
def shape (x : Trio) : Set Trio := {z | Match z x}

theorem shapeEq : shape x = shape y ↔ Match x y ∧ Match y x := by
  constructor
  · intro e
    exact ⟨show x ∈ shape y from e ▸ (show x ∈ shape x from law.refl x),
      show y ∈ shape x from e.symm ▸ (show y ∈ shape y from law.refl y)⟩
  rintro ⟨u,v⟩
  exact Set.ext (fun _ => ⟨fun h => law.trans h u,fun h => law.trans h v⟩)

def Lists (P : Trio → Prop) (pre tail : List Trio) :=
  (∀ x ∈ tail, Live P pre x) ∧ (tail.map shape).Nodup ∧
  ∀ x, Live P pre x → shape x ∈ tail.map shape

theorem Closed.lists (h : Closed t P pre) (pr : Prunable P b) (big : b ≤ t + pre.length)
    (opt : Opt t P (pre++tail)) : Lists P pre tail := by
  have suffix := opt.suffix
  refine ⟨suffix.2.1,?_,?_⟩
  · rw [List.Nodup,List.pairwise_map]
    exact (Profile.necessary suffix.1).1.imp (fun z e => z (shapeEq.mp e))
  intro x hx
  obtain ⟨y,m,e,f⟩ := suffix.maxed.initial law hx (h.small pr big hx).le
  exact List.mem_map.mpr ⟨y,m,shapeEq.mpr ⟨f,e⟩⟩

/-- This finite cardinal is measured on shapes, without vertex numbering. -/
theorem Lists.card (h : Lists P pre tail) :
    ∃ S : Finset (Set Trio), S.card = tail.length ∧
      ∀ r, r ∈ S ↔ ∃ x, Live P pre x ∧ shape x = r := by
  classical
  refine ⟨(tail.map shape).toFinset,by rw [List.toFinset_card_of_nodup h.2.1,List.length_map],?_⟩
  intro r
  rw [List.mem_toFinset]
  constructor
  · intro hr
    obtain ⟨x,m,q⟩ := List.mem_map.mp hr
    exact ⟨x,h.1 x m,q⟩
  rintro ⟨x,m,rfl⟩
  exact h.2.2 x m

theorem Lists.unique (h : Lists P pre tail) (g : Lists P pre ys) : ys.length = tail.length := by
  obtain ⟨S,a,u⟩ := h.card
  obtain ⟨T,d,v⟩ := g.card
  have e : S = T := Finset.ext (fun r => (u r).trans (v r).symm)
  exact d.symm.trans ((congrArg Finset.card e.symm).trans a)

theorem unrestricted (a : ∀ x ∈ xs, cost x ≤ t)
    (order : xs.Pairwise (fun x y => ¬ Match x y)) : Play t xs := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    have h := List.pairwise_cons.mp order
    exact ⟨a x (.head _),h.1,ih (fun y m => Nat.le.step (a y (.tail _ m))) h.2⟩

/-- Every reverse linear extension of the same live shapes works. -/
theorem Closed.replace (h : Closed t P pre) (pr : Prunable P b) (big : b ≤ t + pre.length)
    (opt : Opt t P (pre++tail)) (g : Lists P pre ys)
    (order : ys.Pairwise (fun x y => ¬ Match x y)) : Opt t P (pre++ys) := by
  have a := unrestricted (t:=t+pre.length) (fun x m => (h.small pr big (g.1 x m)).le) order
  have len := (h.lists pr big opt).unique g
  refine ⟨DecimalExchange.join (splitLegal opt.1).1 a (fun x m y k => (g.1 y k).2 x m),?_,?_⟩
  · intro x m
    rcases List.mem_append.mp m with l|l
    · exact opt.2.1 _ (List.mem_append_left _ l)
    exact (g.1 x l).1
  intro us leg all
  rw [List.length_append,len,←List.length_append]
  exact opt.2.2 _ leg all

#print axioms descending
#print axioms globalCap
#print axioms closed
#print axioms Closed.lists
#print axioms Lists.card
#print axioms Closed.replace
end TreeThree.TrioNext
