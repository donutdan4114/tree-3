import TreeThree.EPreludeDefs

/-! A sufficient test for the short plays following D. On the trees used
after turn 4, a zero's descendants form a chain. A weighted sum of four
quantities monotone under meet embeddings separates the remaining terms.
This avoids searching for injections between those trees. -/
namespace TreeThree.EPrelude
open TreeResearch Small Opening
open OpeningHC (D)

private def zeros (T : Bi) :=
  (List.finRange T.n).filter fun i => decide (T.colour i = 0)

private def down (T : Bi) (i : V T) :=
  (List.finRange T.n).filter fun j => decide (T.meet i j = i)

private def up (T : Bi) (i : V T) :=
  (List.finRange T.n).filter fun j => decide (T.meet i j = j)

private theorem inZeros {T : Bi} {i : V T} : i ∈ zeros T ↔ T.colour i = 0 := by
  simp [zeros,List.mem_finRange]

private theorem inDown {T : Bi} {i j : V T} : j ∈ down T i ↔ T.meet i j = i := by
  simp [down,List.mem_finRange]

private theorem inUp {T : Bi} {i j : V T} : j ∈ up T i ↔ T.meet i j = j := by
  simp [up,List.mem_finRange]

private def strict (T : Bi) :=
  (zeros T).all fun x =>
    (zeros T).all (fun y => decide (T.meet x y = x → x = y)) &&
    (down T x).all (fun y => (down T x).all fun z =>
       decide (T.meet y z = y ∨ T.meet y z = z))

private theorem accepts {T : Bi} (a : marked T = true) (ok : strict T = true) :
    after hit D T ∧ ¬ E blocker T := by
  simp only [strict,List.all_eq_true,inZeros,inDown,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨⟨(marked_iff _).mp a,?_,?_⟩,?_⟩
  · intro e
    obtain ⟨x,y,c,d,h,ne⟩ := edge_iff.mp e
    exact ne ((ok x c).1 y d h)
  · intro e
    obtain ⟨x,y,z,c,_,_,⟨xy,n⟩,⟨xz,m⟩,_,eq⟩ := three_iff.mp e
    change T.meet y z = x at eq
    exact ((ok x c).2 y xy z xz).elim
      (fun q => n (eq.symm.trans q)) (fun q => m (eq.symm.trans q))
  · rintro ⟨e⟩
    let f := fun i : Fin 4 => e.f i
    have anc (j : Fin 4) : T.meet (f 0) (f j) = f 0 := by
      have root : ∀ j : Fin 4, blocker.meet (0 : Fin 4) j = (0 : Fin 4) := by decide
      exact (e.infimum _ _).symm.trans (congrArg e.f (root j))
    have pair : T.meet (f 2) (f 3) = f 1 := (e.infimum (2 : Fin 4) (3 : Fin 4)).symm
    have comp := (ok (f 0) (e.label (0 : Fin 4))).2 _ (anc 2) _ (anc 3)
    rw [pair] at comp
    exact comp.elim (fun h => (by decide : (1 : Fin 4) ≠ 2) (e.inj h))
      (fun h => (by decide : (1 : Fin 4) ≠ 3) (e.inj h))

private def greatest {α : Type} (l : List α) (f : α → Nat) :=
  l.foldr (fun x n => max (f x) n) 0

private theorem greatest_le {α : Type} {l : List α} {f : α → Nat} {n : Nat} :
    greatest l f ≤ n ↔ ∀ a ∈ l, f a ≤ n := by
  induction l with
  | nil => simp [greatest]
  | cons a l ih =>
    change max (f a) (greatest l f) ≤ n ↔ _
    simp [max_le_iff,ih]

private theorem subset_le {S T : Bi} (e : Embedding S T) {a : List (V S)} {b : List (V T)}
    (nd : a.Nodup) (h : ∀ x ∈ a, e.f x ∈ b) : a.length ≤ b.length := by
  have sub : a.map e.f ⊆ b := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact h x hx
  have inj : Function.Injective e.f := fun _ _ p => e.inj p
  simpa using ((nd.map inj).subperm sub).length_le

/-- All counts include the zero itself. -/
private def weight (T : Bi) :=
  1000 * greatest (zeros T) (fun x => (down T x).length) +
   100 * greatest (zeros T) (fun x => (up T x).length) + 12 * (zeros T).length + T.n

private theorem weight_le {S T : Bi} (e : Embedding S T) : weight S ≤ weight T := by
  have maps (x : V S) (h : x ∈ zeros S) : e.f x ∈ zeros T :=
    inZeros.mpr ((e.label x).trans (inZeros.mp h))
  have nd (p : V S → Bool) := (List.nodup_finRange S.n).filter p
  have card : S.n ≤ T.n := by
    simpa using Fintype.card_le_of_injective e.f (fun _ _ h => e.inj h)
  have cnt : (zeros S).length ≤ (zeros T).length := subset_le e (nd _) maps
  have below : greatest (zeros S) (fun x => (down S x).length) ≤
      greatest (zeros T) (fun y => (down T y).length) := by
    apply greatest_le.mpr
    intro x hx
    apply le_trans _ (greatest_le.mp (le_refl _) _ (maps x hx))
    exact subset_le e (nd _) fun y hy => inDown.mpr
      ((e.infimum x y).symm.trans (congrArg e.f (inDown.mp hy)))
  have above : greatest (zeros S) (fun x => (up S x).length) ≤
      greatest (zeros T) (fun y => (up T y).length) := by
    apply greatest_le.mpr
    intro x hx
    apply le_trans _ (greatest_le.mp (le_refl _) _ (maps x hx))
    exact subset_le e (nd _) fun y hy => inUp.mpr
      ((e.infimum x y).symm.trans (congrArg e.f (inUp.mp hy)))
  unfold weight
  omega

/-- A proposed placement of a four-vertex pattern in a larger tree. -/
structure Move where
  tree : Bi
  place : Nat → Nat

private def placed (Q : Bi) (m : Move) :=
  let f (i : V Q) : V m.tree :=
    ⟨m.place i.val % m.tree.n,Nat.mod_lt _ m.tree.nonempty⟩
  decide ((∀ i, m.tree.colour (f i) = Q.colour i) ∧
    (∀ i j, f i = f j → i = j) ∧
    (∀ i j, f (Q.meet i j) = m.tree.meet (f i) (f j)))

private theorem placed_ok {Q : Bi} {m : Move} (h : placed Q m = true) : E Q m.tree := by
  unfold placed at h
  dsimp only at h
  obtain ⟨lab,inj,meet⟩ := of_decide_eq_true h
  exact ⟨⟨_,fun {_ _} => inj _ _,lab,meet⟩⟩

def audit (Q : Bi) : Nat → Nat → List Move → Bool
  | _,_,[] => true
  | k,b,m::ms =>
    decide (m.tree.n ≤ k) && marked m.tree && strict m.tree && placed Q m &&
    decide (weight m.tree < b) && audit Q (k+1) (weight m.tree) ms

private theorem sound {Q : Bi} {k b : Nat} {ms : List Move} (h : audit Q k b ms = true) :
    TreeLegal k (ms.map Move.tree) ∧
    ∀ T ∈ ms.map Move.tree, (after hit D T ∧ ¬ E blocker T) ∧ E Q T ∧ weight T < b := by
  induction ms generalizing k b with
  | nil => exact ⟨trivial,by simp⟩
  | cons m ms ih =>
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨size,a⟩,ok⟩,p⟩,w⟩,tail⟩ := h
    obtain ⟨legal,all⟩ := ih tail
    refine ⟨⟨size,?_,legal⟩,?_⟩
    · rintro T ht ⟨e⟩
      exact (Nat.not_le_of_lt (all T ht).2.2) (weight_le e)
    intro T ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨accepts a ok,placed_ok p,w⟩
    obtain ⟨d,t,l⟩ := all T ht
    exact ⟨d,t,Nat.lt_trans l w⟩

private theorem blocker_ok : after hit D blocker := by
  refine ⟨(marked_iff _).mp (by decide +kernel),?_,?_⟩
  · unfold E
    rw [←Alphabet.fits_iff]
    decide +kernel
  · unfold E
    rw [←Alphabet.fits_iff]
    decide +kernel

theorem checked {Q : Bi} {ms : List Move} (len : ms.length = 14)
    (ok : audit Q 5 9999 ms = true) : Prepared Q := by
  obtain ⟨legal,all⟩ := sound ok
  refine ⟨blocker :: ms.map Move.tree,by simp [len],⟨by decide,?_,legal⟩,?_⟩
  · exact fun T h => (all T h).1.2
  intro T h
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨blocker_ok,.inl (Alphabet.fits_iff.mp (by decide +kernel))⟩
  exact ⟨(all T h).1.1,.inr (all T h).2.1⟩

end TreeThree.EPrelude
