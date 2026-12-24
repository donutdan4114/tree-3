import TreeThree.RayAllocate

/-! Realize integer allocations by pruning each positive branch and
omitting empty branches. Rooted embeddings at equal size preserve
the root and therefore cannot decrease the sum of squares. -/
noncomputable section
namespace TreeThree.RayShape
open TreeResearch
open ProfileTrees (E)
variable {d e k : Nat} {f : Fin d → Tree 1} {g : Fin e → Tree 1} {T : Tree 1}

def weight (f : Fin d → Tree 1) := squares (fun i => (f i).n)

theorem weightMono (h : E (node f) (node g)) (s : (node g).n ≤ (node f).n) :
    weight f ≤ weight g := by
  obtain ⟨p,i,u⟩ := atRoot h s
  let v (j) := (g j).n ^ 2
  have a : ∑ j ∈ Finset.univ.image p, v j ≤ ∑ j, v j :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_image (fun _ _ _ _ => @i _ _)] at a
  exact (Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => Nat.pow_le_pow_left (ProfileTrees.mono (u j)) 2)).trans a

theorem crop {x : Fin d → Nat} (small : ∀ i, x i ≤ (f i).n) :
    ∃ e, ∃ g : Fin e → Tree 1, E (node g) (node f) ∧
      (node g).n = 1 + ∑ i, x i ∧ weight g = squares x := by
  let W := { i // 0 < x i }
  let p := (Fintype.equivFin W).symm
  have w (i : Fin (Fintype.card W)) :=
    TrioNext.trim (f (p i).val) (p i).property (small (p i).val)
  choose g eq h using w
  have sum (v : Nat → Nat) (z : v 0 = 0) :
      ∑ i, v (g i).n = ∑ j, v (x j) := by
    let F (j : Fin d) := v (x j)
    calc
      _ = ∑ j : W, F j.val := Fintype.sum_equiv p _ _ (fun i => congrArg v (eq i))
      _ = ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), F i :=
        (Finset.sum_subtype _ (fun _ => by simp) F).symm
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (by
        intro i _ no
        have eq0 : x i = 0 := by simpa using no
        exact (congrArg v eq0).trans z)
  refine ⟨_,g,align (fun i => (p i).val)
    (fun {_ _} e => p.injective (Subtype.ext e)) h,?_,sum (fun n => n^2) rfl⟩
  rw [total]
  exact congrArg (1 + ·) (sum id rfl)

def UniqueAt (T : Tree 1) (k : Nat) :=
  ∀ A B : Tree 1, A.n = k → B.n = k → E A T → E B T → E A B

theorem UniqueAt.restrict {U : Tree 1} (h : UniqueAt T k) (e : E U T) : UniqueAt U k :=
  fun A B a b x y => h A B a b (ProfileTrees.law.trans x e) (ProfileTrees.law.trans y e)

theorem branching (h : 3 ≤ k) (big : k+2 ≤ (node f).n) (many : 2 ≤ d)
    (u : UniqueAt (node f) k) : ∀ i, (f i).n = 1 := by
  let c (i) := (f i).n
  let a : Fin d := ⟨0,by omega⟩
  let b : Fin d := ⟨1,by omega⟩
  obtain ⟨i,_,maxI⟩ := Finset.exists_max_image Finset.univ c ⟨a,Finset.mem_univ _⟩
  have other : ∃ j : Fin d, i ≠ j := by
    by_cases p : i=a
    · exact ⟨b,fun q => by have := congrArg Fin.val (p.symm.trans q); simp [a,b] at this⟩
    exact ⟨a,p⟩
  obtain ⟨j,n⟩ := other
  intro l
  by_contra bad
  have large : 2 ≤ c i := by
    have t : 2 ≤ c l := by unfold c; have := (f l).nonempty; omega
    exact t.trans (maxI _ (Finset.mem_univ _))
  have bound : k-1+2 ≤ ∑ t, c t := by unfold c; rw [total] at big; omega
  obtain ⟨x,y,hx,hy,sx,sy,w⟩ := twoSizes c n large (f j).nonempty
    (maxI _ (Finset.mem_univ _)) (by omega : 2 ≤ k-1) bound
  obtain ⟨_,X,ex,ax,vx⟩ := crop (f:=f) hx
  obtain ⟨_,Y,ey,ay,vy⟩ := crop (f:=f) hy
  rw [sx] at ax
  rw [sy] at ay
  have m := weightMono (u _ _ (by omega) (by omega) ex ey) (by omega)
  omega

#print axioms crop
#print axioms branching
end TreeThree.RayShape
end
