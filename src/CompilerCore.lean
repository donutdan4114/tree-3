import NativeMatching
import Exchange

namespace CompilerCore
open TreeResearch StandardTree

/-- A target child is universal for a forbidden root if every source branch
can enter its subtree. The source may use a different map for each branch. -/
def Universal (s t : Point q) (j : Branch t) :=
  ∀ i : Branch s, Below (pointAt s i) (pointAt t j)

theorem noUniversalAssignment {s t : Point q} (no : ¬Below s t)
    (lab : s.tree.colour s.root=t.tree.colour t.root)
    (g : Branch s → Branch t) (u : ∀ i, Universal s t (g i)) :
    ¬ (∀ i j, g i=g j → i=j) :=
  fun inject => no (glue lab g inject (fun i => u i i))

theorem classifiedOrUniversal (s t : Point q) (j : Branch t) :
    Universal s t j ∨ ∃ i : Branch s, ¬Below (pointAt s i) (pointAt t j) := by
  classical
  by_cases ok : Universal s t j
  · exact Or.inl ok
  · exact Or.inr (Classical.not_forall.mp ok)

/-- Two distinct universal children cannot survive a two-child forbidden pattern.
The two source children can have isomorphic, or different, entire subtrees. -/
theorem binarySpine {s t : Point q} (no : ¬Below s t)
    (lab : s.tree.colour s.root=t.tree.colour t.root)
    (a b : Branch s) (cover : ∀ i : Branch s, i=a ∨ i=b)
    {j k : Branch t} (hj : Universal s t j) (hk : Universal s t k) : j=k := by
  classical
  apply Classical.byContradiction
  intro ne
  let g (i : Branch s) := if i=a then j else k
  apply noUniversalAssignment no lab g (by intro i; dsimp [g]; split <;> assumption)
  intro i h eq
  by_cases ia : i=a
  · by_cases ha : h=a
    · exact ia.trans ha.symm
    · simp only [g,if_pos ia,if_neg ha] at eq; exact (ne eq).elim
  · by_cases ha : h=a
    · simp only [g,if_neg ia,if_pos ha] at eq; exact (ne eq.symm).elim
    · exact ((cover i).resolve_left ia).trans ((cover h).resolve_left ha).symm

theorem unaryNoUniversal {s t : Point q} (no : ¬Below s t)
    (lab : s.tree.colour s.root=t.tree.colour t.root)
    (a : Branch s) (only : ∀ i : Branch s, i=a) (j : Branch t) : ¬Universal s t j :=
  fun u => noUniversalAssignment no lab (fun _ => j) (fun _ => u)
    (fun i k _ => (only i).trans (only k).symm)

/-- Multiplicative replay pays the *whole* suffix, using several strictly
ordered versions of a compiled term. The hypotheses are per-term interface
requirements to be proved for the two native compiler implementations. -/
theorem blockReplay {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    {cost : α → Nat} {mass : β → Nat} (q : Nat) (block : α → List β)
    (width : ∀ x, (block x).length=q)
    (fits : ∀ x i, cost x≤i → Legal S mass (q*(i+1)) (block x))
    (reflects : ∀ x y, ∀ a∈block x, ∀ b∈block y, S a b → R x y)
    {xs : List α} {t : Nat} (valid : Legal R cost t xs) :
    Legal S mass (q*(t+1)) (xs.flatMap block) ∧ (xs.flatMap block).length=q*xs.length := by
  induction xs generalizing t with
  | nil => simp [List.flatMap,Legal]
  | cons x xs ih =>
    obtain ⟨fit,bad,tail⟩ := valid
    obtain ⟨play,len⟩ := ih tail
    simp only [List.flatMap_cons,List.length_append,width,len,List.length_cons]
    refine ⟨DecimalExchange.join (fits x t fit) ?_ ?_,by rw [Nat.mul_succ,Nat.add_comm]⟩
    · simpa [width,Nat.mul_succ] using play
    · intro a ha b hb cmp
      obtain ⟨y,hy,member⟩ := List.mem_flatMap.mp hb
      exact bad y hy (reflects _ _ _ ha _ member cmp)

#print axioms binarySpine
#print axioms blockReplay
end CompilerCore
