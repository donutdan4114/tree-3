import TreeThree.TrioNextLayer

/-! After the one-third cut, comparisons between nonminimal narrow
moves split by the unordered pair of fixed small components. -/
namespace TreeThree.TrioNext
open TreeResearch GlobalExchange
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three pair triple)
open Profile (Present)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail ys : List Trio} {t b k n j r : Nat} {P : Trio → Prop}

variable {i j : Fin 3}

-- One-colour version of DUnique.reverse.
theorem reverse {S T : Tree 1} (e : E S T) (eq : S.n = T.n) : E T S := by
  obtain ⟨f⟩ := e
  have bij : Function.Bijective f.f :=
    (Fintype.bijective_iff_injective_and_card f.f).mpr
      ⟨fun _ _ h => f.inj h,by rw [Fintype.card_fin,Fintype.card_fin,eq]⟩
  let g := Equiv.ofBijective f.f bij
  have section_ (x : Fin T.n) : f.f (g.symm x) = x := g.apply_symm_apply _
  refine ⟨⟨g.symm,fun {_ _} h => g.symm.injective h,?_,?_⟩⟩
  · intro x
    exact (f.label (g.symm x)).symm.trans (congrArg T.colour (section_ x))
  intro x y
  apply f.inj
  rw [section_,f.infimum,section_,section_]

def SameTag (x : Trio) (i : Fin 3) (y : Trio) (j : Fin 3) :=
  ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ f i = j ∧
    ∀ l, l ≠ i → E (x l) (y (f l)) ∧ E (y (f l)) (x l)

theorem narrowSize (no : ¬ Wide 4 x) (big : 4 ≤ (x i).n) (l : Fin 3) (ne : l ≠ i) :
    (x l).n ≤ 3 := Nat.le_of_not_gt (fun h => no ⟨l,i,ne,h,big⟩)

theorem sameSize (cases : (Pair x ∧ Pair y) ∨ (Three x ∧ Three y))
    (no : ¬ Wide 4 y) (big : 4 ≤ (y j).n)
    {f : Fin 3 → Fin 3} (inj : Function.Injective f) (eq : f i = j)
    (sub : ∀ l, E (x l) (y (f l))) (l : Fin 3) (ne : l ≠ i) :
    (x l).n = (y (f l)).n := by
  have h := ProfileTrees.mono (sub l)
  have cap := narrowSize no big (f l) (fun e => ne (inj (e.trans eq.symm)))
  rcases cases with ⟨⟨a,u,v⟩,⟨b,m,_⟩⟩|⟨r,_⟩
  · by_cases p : l=a
    · obtain ⟨r,q⟩ := Finite.surjective_of_injective inj b
      have n := ProfileTrees.mono (sub r)
      rw [q] at n
      have t : r=a := by
        by_contra neq
        have := v r neq
        omega
      rw [p,←t,q,m,t,u]
    have := v l p
    omega
  have := r l
  omega

theorem tagged (cases : (Pair x ∧ Pair y) ∨ (Three x ∧ Three y))
    (no : ¬ Wide 4 y) (large : 4 ≤ (x i).n) (big : 4 ≤ (y j).n) :
    Match x y ↔ SameTag x i y j ∧ E (x i) (y j) := by
  constructor
  · rintro ⟨f,inj,sub⟩
    have eq : f i = j := by
      by_contra ne
      have := narrowSize no big _ ne
      have := ProfileTrees.mono (sub i)
      omega
    exact ⟨⟨f,inj,eq,fun l ne => ⟨sub l,reverse (sub l)
      (sameSize cases no big inj eq sub l ne)⟩⟩,by rw [←eq]; exact sub i⟩
  rintro ⟨⟨f,inj,eq,small⟩,var⟩
  refine ⟨f,inj,?_⟩
  intro l
  by_cases p : l=i
  · rw [p,eq]; exact var
  exact (small l p).1

#print axioms tagged
end TreeThree.TrioNext
