import TreeThree.TagPeakLayer
import TreeThree.RayExtend

/-! Two one-vertex extensions can identify a given unordered triple. -/
noncomputable section
namespace TreeThree.TagPeak
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail : List Trio} {t s b k n m : Nat} {P : Trio → Prop}
variable {i : Fin 3} {u : Bool}
open TrioMore (Pair Three pair triple)
open scoped Classical

theorem shared {A B : Tree 1}
    (ha : A.n = (x i).n+1)
    (diff : ¬ E A B) (top : ∀ j, (x j).n ≤ (x i).n)
    (both : ∀ T : Tree 1, T.n = (x i).n → E T A → E T B → E T (x i))
    (eq : cost y = cost x) (a : Match y (put x i A)) (b' : Match y (put x i B)) :
    Match y x := by
  obtain ⟨f,inj,sf⟩ := a
  obtain ⟨g,ig,sg⟩ := b'
  let p := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  let q := Equiv.ofBijective g ⟨ig,Finite.surjective_of_injective ig⟩
  have bound (j) : (y j).n ≤ (x (p j)).n := by
    change (y j).n ≤ (x (f j)).n
    have u := sf j
    have v := sg j
    by_cases fi : f j = i
    · simp only [put,fi,if_true] at u
      rw [fi]
      by_contra! big
      by_cases gi : g j = i
      · simp only [put,gi,if_true] at v
        have := ProfileTrees.mono u
        exact diff (ProfileTrees.law.trans (reverse u (by omega)) v)
      simp only [put,if_neg gi] at v
      exact (not_le_of_lt big) ((ProfileTrees.mono v).trans (top _))
    simpa only [put,if_neg fi] using ProfileTrees.mono u
  have sz : ∀ j, (y j).n = (x (p j)).n := by
    have sum : (∑ j, (y j).n) = ∑ j, (x (p j)).n := by
      rw [Equiv.sum_comp p (fun j => (x j).n)]
      simpa [cost,Fin.sum_univ_succ,Nat.add_assoc] using eq
    rw [Finset.sum_eq_sum_iff_of_le (g:=fun j => (x (p j)).n) (fun j _ => bound j)] at sum
    exact fun j => sum j (Finset.mem_univ _)
  refine ⟨f,inj,?_⟩
  intro j
  have u := sf j
  by_cases fi : f j = i
  · simp only [put,fi,if_true] at u
    rw [fi]
    have d := sz j
    change (y j).n = (x (f j)).n at d
    rw [fi] at d
    apply both _ d u
    by_contra no
    let w (T : Tree 1) : Nat := if E (y j) T then 1 else 0
    have mono {S T : Tree 1} (e : E S T) : w S ≤ w T := by
      by_cases h : E (y j) S
      · simp [w,h,ProfileTrees.law.trans h e]
      simp [w,h]
    have lower : ∑ l, w (y l) ≤ ∑ l, w (put x i B l) := by
      rw [← Equiv.sum_comp q (fun l => w (put x i B l))]
      exact Finset.sum_le_sum (fun l _ => mono (sg l))
    have higher : ∑ l, w (put x i B l) < ∑ l, w (y l) := by
      rw [← Equiv.sum_comp p (fun l => w (put x i B l))]
      apply Finset.sum_lt_sum
      · intro l _
        change w (put x i B (f l)) ≤ w (y l)
        by_cases h : f l = i
        · simp [put,h,w,no]
        have r := sf l
        simp only [put,if_neg h] at r ⊢
        exact mono (reverse r (sz l))
      refine ⟨j,Finset.mem_univ _,?_⟩
      change w (put x i B (f j)) < w (y j)
      simp [put,fi,w,no,ProfileTrees.law.refl]
    omega
  simpa only [put,if_neg fi] using u

def Lift (P : Trio → Prop) (x a : Trio) :=
  P a ∧ Match x a ∧ cost a = cost x + 1

theorem witnesses (r : Rule P b) (p : P x) :
    ∃ a c, Lift P x a ∧ Lift P x c ∧ ¬ Match a c ∧
      ∀ y, cost y = cost x → Match y a → Match y c → Match y x := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun j => (x j).n)
    ⟨0,Finset.mem_univ _⟩
  have top (j) : (x j).n ≤ (x i).n := h j (Finset.mem_univ _)
  have big : 3 ≤ (x i).n := by
    have := r.minCost
    have c := r.floor p
    have := top 0
    have := top 1
    have := top 2
    unfold cost at c
    omega
  obtain ⟨A,B,ha,hb,ea,eb,diff,both⟩ := RayShape.separate big
  have step {T : Tree 1} (sz : T.n = (x i).n+1) (e : E (x i) T) :
      Lift P x (put x i T) := by
    refine ⟨?_,⟨id,Function.injective_id,?_⟩,?_⟩
    · rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · obtain ⟨k,l,m⟩ := p
        have ne : k ≠ i := by rintro rfl; omega
        refine ⟨k,by simp [put,ne,l],?_⟩
        intro j n
        by_cases q : j=i
        · simp only [put,q,if_true]; omega
        simpa [put,q] using m j n
      intro j
      by_cases q : j=i
      · simp only [put,q,if_true]; omega
      simpa [put,q] using p j
    · intro j
      by_cases q : j=i
      · simpa [put,q] using e
      simpa [put,q] using ProfileTrees.law.refl (x j)
    · have := put_cost (x:=x) (i:=i) (A:=T)
      omega
  refine ⟨_,_,step ha ea,step hb eb,?_,fun _ => shared ha diff top both⟩
  rintro ⟨f,_,g⟩
  have u := g i
  by_cases eq : f i = i
  · exact diff (by simpa [put,eq] using u)
  have v := ProfileTrees.mono u
  simp only [put,if_true,if_neg eq] at v
  have := top (f i)
  omega

theorem grow (r : Rule P b) (p : P x) (lo : cost x ≤ s) :
    ∃ a, P a ∧ Match x a ∧ cost a = s := by
  induction s,lo using Nat.le_induction with
  | base => exact ⟨x,p,law.refl _,rfl⟩
  | succ _ _ ih =>
    obtain ⟨z,q,e,c⟩ := ih
    obtain ⟨a,_,⟨f,g,l⟩,_⟩ := witnesses r q
    exact ⟨a,f,law.trans e g,by omega⟩

#print axioms shared
#print axioms witnesses
end TreeThree.TagPeak
end
