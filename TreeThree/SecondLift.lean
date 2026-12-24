import TreeThree.TagPeakFirst

/-! Two different affordable extensions avoiding the first shape.
When the arm sizes differ we can use two different slots. Counting the
arms above a fixed tree handles repeated arms and arbitrary permutations. -/
noncomputable section
namespace TreeThree.SecondLift
open TreeResearch TrioNext TagTail
open QuadPhase (Trio Match cost)
open TrioMore (Three Pair)
open TagPeak (Lift)
open ProfileTrees (E)
open scoped Classical
variable {x z : Trio} {i j : Fin 3} {A B C : Tree 1} {P : Trio → Prop} {b : Nat}

def hit (A B : Tree 1) : Nat := if E A B then 1 else 0

def count (A : Tree 1) (z : Trio) := ∑ j, hit A (z j)

theorem hitMono (e : E B C) : hit A B ≤ hit A C := by
  by_cases h : E A B
  · simp [hit,h,ProfileTrees.law.trans h e]
  simp [hit,h]

theorem countMono (e : Match x z) (A : Tree 1) : count A x ≤ count A z := by
  obtain ⟨f,inj,h⟩ := e
  let p := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  unfold count
  rw [← Equiv.sum_comp p (fun i => hit A (z i))]
  exact Finset.sum_le_sum (fun i _ => hitMono (h i))

theorem avoids (gap : count A z < count A x) (i : Fin 3) (h : ¬ E A B) :
    ¬ Match x (put z i B) := by
  intro e
  have low : count A (put z i B) ≤ count A z := by
    apply Finset.sum_le_sum
    intro j _
    by_cases a : j = i
    · simp [put,a,hit,h]
    simp [put,a]
  exact (not_le_of_lt gap) ((countMono e A).trans low)

/-- A blocked largest-arm extension gives a single witness of the
multiplicity deficit. The witness also controls changes to other arms. -/
theorem critical (top : ∀ j, (z j).n ≤ (z i).n) (eq : cost x = cost z)
    (no : ¬ Match x z) (blocked : Match x (put z i B)) :
    ∃ A : Tree 1, (z i).n ≤ A.n ∧ ¬ E A (z i) ∧ count A z < count A x := by
  by_cases large : ∃ k, (z i).n < (x k).n
  · obtain ⟨k,h⟩ := large
    have never (j) : ¬ E (x k) (z j) := fun e => (not_le_of_lt h) ((ProfileTrees.mono e).trans (top _))
    refine ⟨x k,h.le,never _,?_⟩
    apply Finset.sum_lt_sum
    · intro j _
      simp [hit,never j]
    exact ⟨k,Finset.mem_univ _,by simp [hit,never k,ProfileTrees.law.refl]⟩
  push_neg at large
  obtain ⟨f,inj,h⟩ := blocked
  let p := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  have bound (j) : (x j).n ≤ (z (p j)).n := by
    change (x j).n ≤ (z (f j)).n
    by_cases l : f j = i
    · rw [l]; exact large j
    simpa [put,l] using ProfileTrees.mono (h j)
  have sz (j) : (x j).n = (z (f j)).n := by
    have sum : (∑ j, (x j).n) = ∑ j, (z (p j)).n := by
      rw [Equiv.sum_comp p (fun j => (z j).n)]
      simpa [cost,Fin.sum_univ_succ,Nat.add_assoc] using eq
    rw [Finset.sum_eq_sum_iff_of_le (g:=fun j => (z (p j)).n) (fun j _ => bound j)] at sum
    exact sum j (Finset.mem_univ _)
  obtain ⟨k,key⟩ := Finite.surjective_of_injective inj i
  have keep (j) (ne : j ≠ k) : E (x j) (z (f j)) := by
    have l : f j ≠ i := fun e => ne (inj (e.trans key.symm))
    simpa [put,l] using h j
  have fail : ¬ E (x k) (z i) := by
    intro fits
    refine no ⟨f,inj,fun j => ?_⟩
    by_cases n : j=k
    · rw [n,key]; exact fits
    exact keep j n
  refine ⟨x k,by rw [sz,key],fail,?_⟩
  unfold count
  rw [← Equiv.sum_comp p (fun j => hit (x k) (z j))]
  apply Finset.sum_lt_sum
  · intro j _
    change hit (x k) (z (f j)) ≤ _
    by_cases n : j=k
    · simp [n,key,hit,fail]
    exact hitMono (reverse (keep j n) (sz _))
  refine ⟨k,Finset.mem_univ _,?_⟩
  change hit (x k) (z (f k)) < _
  simp [key,hit,fail,ProfileTrees.law.refl]

theorem liftAt (r : Rule P b) (pz : P z) (big : 3 ≤ (z i).n)
    (sz : B.n = (z i).n+1) (e : E (z i) B) : Lift P z (put z i B) := by
  refine ⟨?_,⟨id,Function.injective_id,?_⟩,?_⟩
  · rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨k,l,m⟩ := pz
      have ne : k ≠ i := by rintro rfl; omega
      refine ⟨k,by simp [put,ne,l],?_⟩
      intro j n
      by_cases q : j=i
      · simp only [put,q,if_true]; omega
      simpa [put,q] using m j n
    intro j
    by_cases q : j=i
    · simp only [put,q,if_true]; omega
    simpa [put,q] using pz j
  · intro j
    by_cases q : j=i
    · simpa [put,q] using e
    simpa [put,q] using ProfileTrees.law.refl (z j)
  have := put_cost (x:=z) (i:=i) (A:=B)
  omega

theorem distinct (top : ∀ j, (z j).n ≤ (z i).n) (sz : B.n = (z i).n+1)
    (ne : ¬ E B C) : ¬ Match (put z i B) (put z i C) := by
  rintro ⟨f,_,g⟩
  have u := g i
  by_cases eq : f i = i
  · exact ne (by simpa [put,eq] using u)
  have v := ProfileTrees.mono u
  simp only [put,if_true,if_neg eq] at v
  have := top (f i)
  omega

theorem unequal (r : Rule P b) (pz : P z) (eq : cost x = cost z)
    (no : ¬ Match x z) (top : ∀ j, (z j).n ≤ (z i).n)
    (big : 3 ≤ (z j).n) (smaller : (z j).n < (z i).n) :
    ∃ a c, Lift P z a ∧ Lift P z c ∧ ¬ Match a c ∧ ¬ Match x a ∧ ¬ Match x c := by
  have large : 3 ≤ (z i).n := by omega
  obtain ⟨U,L,u,l,eu,el,diff,meet⟩ := RayShape.separate large
  have ul := liftAt r pz large u eu
  have ll := liftAt r pz large l el
  by_cases all : ¬ Match x (put z i U) ∧ ¬ Match x (put z i L)
  · exact ⟨_,_,ul,ll,distinct top u diff,all⟩
  obtain ⟨A,size,miss,gap⟩ : ∃ A : Tree 1, (z i).n ≤ A.n ∧ ¬ E A (z i) ∧ count A z < count A x := by
    by_cases h : Match x (put z i U)
    · exact critical top eq no h
    exact critical top eq no (Classical.byContradiction (fun k => all ⟨h,k⟩))
  obtain ⟨B,bsize,blive,bok⟩ : ∃ B : Tree 1, B.n = (z i).n+1 ∧
      Lift P z (put z i B) ∧ ¬ Match x (put z i B) := by
    by_cases h : Match x (put z i U)
    · exact ⟨L,l,ll,fun k => no (TagPeak.shared u diff top meet eq h k)⟩
    exact ⟨U,u,ul,h⟩
  obtain ⟨D,F,d,f,ed,ef,other,_⟩ := RayShape.separate big
  obtain ⟨C,csize,clive,cok⟩ : ∃ C : Tree 1, C.n = (z j).n+1 ∧
      Lift P z (put z j C) ∧ ¬ E A C := by
    by_cases h : E A D
    · have := ProfileTrees.mono h
      exact ⟨F,f,liftAt r pz big f ef,fun k =>
        other (ProfileTrees.law.trans (reverse h (by omega)) k)⟩
    exact ⟨D,d,liftAt r pz big d ed,h⟩
  refine ⟨_,_,blive,clive,?_,bok,avoids gap j cok⟩
  rintro ⟨g,_,h⟩
  have v := ProfileTrees.mono (h i)
  have w := top (g i)
  by_cases p : g i=j
  · simp only [put,if_true,p] at v
    omega
  simp only [put,if_true,if_neg p] at v
  omega

theorem two (pz : Three z) (eq : cost x = cost z)
    (res : cost z % 3 ≠ 0) (no : ¬ Match x z) :
    ∃ a c, Lift Three z a ∧ Lift Three z c ∧ ¬ Match a c ∧ ¬ Match x a ∧ ¬ Match x c := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun j => (z j).n)
    ⟨0,Finset.mem_univ _⟩
  have top (j) : (z j).n ≤ (z i).n := h j (Finset.mem_univ _)
  obtain ⟨j,lt⟩ : ∃ j, (z j).n < (z i).n := by
    by_contra! f
    have c : cost z = 3*(z i).n := by
      have := top 0
      have := top 1
      have := top 2
      have := f 0
      have := f 1
      have := f 2
      unfold cost
      omega
    omega
  exact unequal (b:=9) (.inr ⟨rfl,rfl⟩) pz eq no top (pz j) lt

#print axioms critical
#print axioms unequal
#print axioms two
end TreeThree.SecondLift
end
