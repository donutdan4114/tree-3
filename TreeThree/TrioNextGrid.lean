import TreeThree.TrioNextFrozen

/-! Count a rectangle of distinct compulsory shapes by independently
pruning two components. Use the largest and second largest sizes to
distinguish shapes even though the components are unordered. -/
namespace TreeThree.TrioNext
open TreeResearch GlobalExchange
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair Three pair triple)
open Profile (Present)
open ProfileTrees (E)
variable {x y z : Trio} {xs pre tail ys : List Trio} {t b k n j r : Nat} {P : Trio → Prop}

def Wide (q : Nat) (x : Trio) :=
  ∃ i j, i ≠ j ∧ q ≤ (x i).n ∧ q ≤ (x j).n

def Tall (q : Nat) (x : Trio) := ∃ i, q ≤ (x i).n

theorem Wide.up (h : Wide k x) (e : Match x y) : Wide k y := by
  obtain ⟨i,j,ne,u,v⟩ := h
  obtain ⟨f,inj,a⟩ := e
  exact ⟨_,_,fun w => ne (inj w),u.trans (ProfileTrees.mono (a i)),v.trans (ProfileTrees.mono (a j))⟩

theorem Tall.up (h : Tall k x) (e : Match x y) : Tall k y := by
  obtain ⟨i,l⟩ := h
  obtain ⟨f,_,a⟩ := e
  exact ⟨_,l.trans (ProfileTrees.mono (a i))⟩

theorem Wide.withTall (h : Wide k x) (a : Tall n x) :
    ∃ i j, i ≠ j ∧ k ≤ (x i).n ∧ n ≤ (x j).n := by
  obtain ⟨i,j,l,u,v⟩ := h
  obtain ⟨m,s⟩ := a
  by_cases e : i=m
  · subst m
    exact ⟨j,i,l.symm,v,s⟩
  exact ⟨i,m,e,u,s⟩

theorem notTall {m : Nat} (h : ¬Tall m x) (i) : (x i).n < m := by
  exact Nat.lt_of_not_ge (fun e => h ⟨i,e⟩)

theorem costBound (x : Trio) {i j : Fin 3} (ne : i ≠ j)
    (small : ∀ l, l ≠ i → l ≠ j → (x l).n ≤ k) :
    cost x ≤ (x i).n + (x j).n + k := by
  have a := small 0
  have b := small 1
  have c := small 2
  unfold cost
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) j with rfl|rfl|rfl <;> omega

def Cell (u v : Nat) (x : Trio) :=
  Wide u x ∧ ¬Wide (u+1) x ∧ Tall v x ∧ ¬Tall (v+1) x

theorem Cell.compare {u v w z : Nat} (l : Cell u v x) (r : Cell w z y) (e : Match x y) :
    u ≤ w ∧ v ≤ z := by
  obtain ⟨i,j,ne,a,b⟩ := l.1.up e
  obtain ⟨d,n⟩ := l.2.2.1.up e
  exact ⟨Nat.le_of_not_gt (fun a' => r.2.1 ⟨i,j,ne,a'.trans_le a,a'.trans_le b⟩),
    Nat.le_of_not_gt (fun b' => r.2.2.2 ⟨d,b'.trans_le n⟩)⟩

theorem cell (pr : Prunable P b) (h : P x) {u v : Nat} (lo : 3 ≤ u) (le : u ≤ v)
    {i j : Fin 3} (ne : i ≠ j) (a : u ≤ (x i).n) (d : v ≤ (x j).n) :
    ∃ y, P y ∧ Match y x ∧ cost y ≤ u+v+3 ∧ Cell u v y := by
  obtain ⟨l,_,cap,ok⟩ := pr x h
  let m (k : Fin 3) := if k=i then u else if k=j then v else l k
  have bounds (k) : l k ≤ m k ∧ m k ≤ (x k).n := by
    have := cap k
    unfold m
    split
    · subst k; omega
    split
    · subst k; omega
    omega
  choose y sz e using fun k => trim (x k) ((cap k).1.trans (bounds k).1) (bounds k).2
  have eq : (y i).n = u := by simp [sz,m]
  have eq' : (y j).n = v := by simp [sz,m,ne.symm]
  have small (k) (p : k ≠ i) (q : k ≠ j) : (y k).n ≤ 3 := by
    rw [sz]
    simpa [m,p,q] using (cap k).2.1
  have bound (k) (q : k ≠ j) : (y k).n ≤ u := by
    by_cases p : k=i
    · subst k; exact eq.le
    exact (small k p q).trans lo
  refine ⟨y,ok y (fun k => by rw [sz]; exact bounds k),⟨id,Function.injective_id,e⟩,
    by simpa [eq,eq'] using costBound y ne small,⟨i,j,ne,eq.ge,le.trans eq'.ge⟩,?_,⟨j,eq'.ge⟩,?_⟩
  · rintro ⟨k,r,p,a,d⟩
    by_cases q : k=j
    · subst k
      have := bound r p.symm
      omega
    have := bound k q
    omega
  rintro ⟨k,g⟩
  by_cases q : k=j
  · subst k; omega
  have := bound k q
  omega

/-- Each admissible branch-size pair contributes a distinct shape
somewhere in the continuation, even for a candidate not selected. -/
theorem rectangle (pr : Prunable P b) (opt : Opt t P (pre++tail))
    (h : Live P pre x) (w : Wide (k+2) x) (a : Tall (k+n+1) x)
    (enough : 2*k+n+6 ≤ t+pre.length ∨ x ∈ tail) : k*n ≤ tail.length := by
  obtain ⟨i,j,ne,u,v⟩ := w.withTall a
  have c (ij : Fin k × Fin n) := cell pr h.1 (u:=ij.1.val+3) (v:=ij.2.val+k+2)
    (by omega) (by omega) ne (by omega) (by omega)
  choose f g using c
  have hits (l) : Present Match tail (f l) := by
    obtain ⟨r,e,fit,_⟩ := g l
    have q : Live P pre (f l) := ⟨r,fun z m d => h.2 z m (law.trans d e)⟩
    rcases enough with a|b
    · exact opt.suffix.maxed.initial law q (by omega)
    exact opt.suffix.maxed.downward law mono q b e
  have cap := count f hits (by
    intro r s a d
    have l := (g r).2.2.2.compare (g s).2.2.2 a
    have m := (g s).2.2.2.compare (g r).2.2.2 d
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  simpa using cap

#print axioms rectangle
end TreeThree.TrioNext
