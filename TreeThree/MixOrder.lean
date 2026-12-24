import TreeThree.MixReplay
import TreeThree.MixPair

/-! Choose the order of the three arms for coding. If all arms take the
first source arm, the other two cannot both take the same fixed fork. -/
noncomputable section
namespace TreeThree.MixOrder
open QuadPhase (Trio Match cost)
open ProfileTrees (E)
open GuardPair (fork)
variable {T U V W I J B P T' U' V' : TreeResearch.Tree 1} {x y : Trio}

def Both (x y : Trio) := Match x y ∧ Match y x

theorem vec (h : E T T') (u : E U U') (v : E V V') : Match ![T,U,V] ![T',U',V'] := by
  refine ⟨id,Function.injective_id,fun i => ?_⟩
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact h
  · exact u
  exact v

theorem either (h : E T T') (e : E U U' ∧ E V V' ∨ E U V' ∧ E V U') :
    Match ![T,U,V] ![T',U',V'] := by
  rcases e with ⟨u,v⟩|⟨u,v⟩
  · exact vec h u v
  refine ⟨![0,2,1],by decide,fun i => ?_⟩
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact h
  · exact u
  exact v

theorem both {f : Fin 3 → Fin 3} (h : Function.Injective f) (e : ∀ i, y i = x (f i)) :
    Both x y := by
  let g := Equiv.ofBijective f ⟨h,Finite.surjective_of_injective h⟩
  refine ⟨⟨g.symm,g.symm.injective,fun i => ?_⟩,⟨f,h,fun i => ?_⟩⟩
  · rw [e,show f (g.symm i) = i from g.apply_symm_apply _]
    exact ProfileTrees.law.refl _
  rw [e]
  exact ProfileTrees.law.refl _

theorem orient (x : Trio) (i : Fin 3) : ∃ U V, Both x ![x i,U,V] := by
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · refine ⟨x 1,x 2,both (f:=id) Function.injective_id ?_⟩
    intro j; rcases (by decide : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2) j with rfl|rfl|rfl <;> rfl
  · refine ⟨x 0,x 2,both (f:=![1,0,2]) (by decide) ?_⟩
    intro j; rcases (by decide : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2) j with rfl|rfl|rfl <;> rfl
  refine ⟨x 0,x 1,both (f:=![2,0,1]) (by decide) ?_⟩
  intro j; rcases (by decide : ∀ a : Fin 3, a=0 ∨ a=1 ∨ a=2) j with rfl|rfl|rfl <;> rfl

theorem Both.price (h : Both x ![T,U,V]) : cost x = T.n+U.n+V.n :=
  le_antisymm (TrioNext.mono h.1) (TrioNext.mono h.2)

theorem Both.wrap (a : Both x ![T,U,V]) (b : Both y ![T',U',V'])
    (h : E T T') (e : E U U' ∧ E V V' ∨ E U V' ∧ E V U') : Match x y :=
  TrioNext.law.trans a.1 (TrioNext.law.trans (either h e) b.2)

theorem twoMissing (all : ∀ i, E B (x i)) (miss : ¬ Match ![B,I,J] x)
    (a : E I P) (b : E J P) :
    ∃ W U V, Both x ![W,U,V] ∧ ¬ E P U ∧ ¬ E P V := by
  have one (i) (yes : E P (x i)) (j) (ne : i ≠ j) : ¬ E P (x j) := by
    intro e
    obtain ⟨k,h⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3,
      Function.Injective (![k,i,j] : Fin 3 → Fin 3)) i j ne
    apply miss
    refine ⟨![k,i,j],h,?_⟩
    intro l
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) l with rfl|rfl|rfl
    · exact all k
    · exact ProfileTrees.law.trans a yes
    exact ProfileTrees.law.trans b e
  have v : ∃ i : Fin 3, ∀ j, i ≠ j → ¬ E P (x j) := by
    by_cases see : ∃ i, E P (x i)
    · obtain ⟨i,h⟩ := see
      exact ⟨i,one i h⟩
    exact ⟨0,fun j _ e => see ⟨j,e⟩⟩
  obtain ⟨i,z⟩ := v
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · refine ⟨_,_,_,both (x:=x) (y:=![x 0,x 1,x 2]) (f:=id) Function.injective_id ?_,
      z 1 (by decide),z 2 (by decide)⟩
    intro j; rcases (by decide : ∀ l : Fin 3, l=0 ∨ l=1 ∨ l=2) j with rfl|rfl|rfl <;> rfl
  · refine ⟨_,_,_,both (x:=x) (y:=![x 1,x 0,x 2]) (f:=![1,0,2]) (by decide) ?_,
      z 0 (by decide),z 2 (by decide)⟩
    intro j; rcases (by decide : ∀ l : Fin 3, l=0 ∨ l=1 ∨ l=2) j with rfl|rfl|rfl <;> rfl
  refine ⟨_,_,_,both (x:=x) (y:=![x 2,x 0,x 1]) (f:=![2,0,1]) (by decide) ?_,
    z 0 (by decide),z 1 (by decide)⟩
  intro j; rcases (by decide : ∀ l : Fin 3, l=0 ∨ l=1 ∨ l=2) j with rfl|rfl|rfl <;> rfl

#print axioms twoMissing
end TreeThree.MixOrder
end
