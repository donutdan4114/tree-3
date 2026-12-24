import TreeThree.VectorGrowth
import TreeThree.VectorTag

/-! A vector of multiplicities on the children of the fixed root.
Earlier coordinates are held constant while each later coordinate
runs a fresh countdown. Every tick uses a full Pair play. -/
noncomputable section
namespace TreeThree.VectorRun
open TreeResearch
open ProfileTrees (E)
open QuadPhase (Trio Play)
open TrioMore (pair)
open GoucherRuns (weak weakGrow)
open GuardTriple (gain move)
open GraftRows (Uses)
open VectorTag (mass hits tag)
open RayShape (node)
open MarkerGrowth (iterate)
open VectorGrowth (level grow)

variable {A B : Tree 1} {m n t s z d q k b : Nat} {f : Fin m → Tree 1}
variable {xs : List (Tree 1)} {P Q : List (Tree 1) → Prop}

def Allowed (A : Tree 1) (xs : List (Tree 1)) :=
  xs ≠ [] ∧ ∀ V ∈ xs, ¬ E A V

def Run (A : Tree 1) (f : Fin m → Tree 1) (t z : Nat) (P : List (Tree 1) → Prop) :=
  ∃ ps, Play t ps ∧ weak z ≤ ps.length ∧
    ∀ p ∈ ps, ∃ ws, Allowed A ws ∧ Uses A (tag f ws) p ∧ P ws

theorem Run.imp (r : Run A f t z P) (h : ∀ ws, P ws → Q ws) : Run A f t z Q := by
  obtain ⟨ps,ok,low,seen⟩ := r
  refine ⟨ps,ok,low,?_⟩
  intro p mem
  obtain ⟨ws,good,u,v⟩ := seen p mem
  exact ⟨ws,good,u,h _ v⟩

/-- Preserve the last weak call in the Pair lower bound. It covers the
entire next vector even after the dimension has increased. -/
theorem funded (hz : 1 ≤ z) : weak (gain z) ≤ pair (3*z+7) := by
  have e := GuardPair.allRows (x:=z) (t:=3*z+7) hz (by omega)
  rw [show weak z = weak z - 1 + 1 by have := weakGrow z; omega,SafeGrowth.last] at e
  exact e

theorem row (eq : A.n = (node f).n) (good : Allowed A xs) (prop : P xs)
    (hz : 1 ≤ z) (fit : 3*A.n + mass xs + 3*z + 10 ≤ t) :
    Run A f t (gain z) P := by
  obtain ⟨us,ok,a,len⟩ := (TrioMore.pairSpec (3*z+7)).1
  have safe := VectorTag.barrier eq good.2
  refine ⟨us.map (move A (tag f xs)),GuardTriple.playBarrier ok a safe
    (by rw [VectorTag.size]; omega),?_,?_⟩
  · rw [List.length_map,len]
    exact funded hz
  intro p hp
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp hp
  exact ⟨xs,good,⟨u,a u h,rfl⟩,prop⟩

/-- A strict separation at any one test tree B suffices for concatenation. -/
theorem Run.follow {w : Nat} (first : Run A f t z P)
    (a : E A (node f)) (eq : A.n = (node f).n)
    (base : s ≤ t) (next : ∀ v, s + weak z ≤ v → Run A f v w Q)
    (sep : ∀ xs ys, P xs → Q ys → hits B ys < hits B xs) :
    Run A f t w (fun ws => P ws ∨ Q ws) := by
  obtain ⟨ps,ok,low,seen⟩ := first
  obtain ⟨rs,after,out,used⟩ := next (t+ps.length) (Nat.add_le_add base low)
  refine ⟨ps++rs,DecimalExchange.join ok after ?_,?_,?_⟩
  · intro p h r g e
    obtain ⟨xs,_,u,hp⟩ := seen p h
    obtain ⟨ys,good,v,hq⟩ := used r g
    have sub := GraftRows.reflects u v (VectorTag.barrier eq good.2) e
    exact (not_le_of_gt (sep xs ys hp hq)) (VectorTag.counts a eq good.2 sub B)
  · rw [List.length_append]
    exact out.trans (Nat.le_add_left _ _)
  intro p h
  rcases List.mem_append.mp h with l|r
  · obtain ⟨xs,good,u,hp⟩ := seen p l
    exact ⟨xs,good,u,.inl hp⟩
  obtain ⟨xs,good,u,hq⟩ := used p r
  exact ⟨xs,good,u,.inr hq⟩

/-- Descend through n values of the test count. The starting input of
each subplay is the preceding output, not the original input. -/
theorem countdown {g : Nat → Nat} (a : E A (node f)) (eq : A.n = (node f).n)
    (up : ∀ u, u ≤ g u) (pos : 1 ≤ n) (fit : s + weak z ≤ t)
    (step : ∀ i < n, ∀ u, z ≤ u → ∀ v, s + weak u ≤ v →
      Run A f v (g u) (fun ws => P ws ∧ hits B ws = b+i)) :
    Run A f t (iterate g n z) (fun ws => P ws ∧ hits B ws < b+n) := by
  induction n,pos using Nat.le_induction generalizing z t with
  | base =>
    apply (step 0 (by decide) z le_rfl t fit).imp
    rintro ws ⟨p,h⟩
    exact ⟨p,by omega⟩
  | succ n _ ih =>
    have first := step n (by omega) z le_rfl t fit
    have next (v) (hv : s + weak (g z) ≤ v) :
        Run A f v (iterate g n (g z)) (fun ws => P ws ∧ hits B ws < b+n) := by
      apply ih hv
      intro i hi u hu w hw
      exact step i (by omega) u ((up z).trans hu) w hw
    rw [iterate]
    apply (first.follow a eq (by omega : s ≤ t) next
      (B:=B) (fun _ _ l r => by rw [l.2]; exact r.2)).imp
    rintro ws (⟨p,h⟩|⟨p,h⟩) <;> exact ⟨p,by omega⟩

theorem cubic (hz : 16 ≤ z) : (4+z*z)*z ≤ weak z := by
  apply le_trans _ (Spine.weakExp z (by omega))
  induction z,hz using Nat.le_induction with
  | base => decide
  | succ z h ih =>
    rw [Nat.pow_succ]
    nlinarith [Nat.mul_le_mul_right (z*z) h]

/-- Suffix coordinates have smaller letters. Appending them cannot
change the hit count of the coordinate just played. -/
def Expanded (xs : List (Tree 1)) (B : Tree 1) (d : Nat) (ws : List (Tree 1)) :=
  ∃ vs, ws = xs ++ vs ∧ ∀ V ∈ vs, V.n ≤ d ∧ ¬ E B V

private theorem record {V : Tree 1} {i : Nat} {ws : List (Tree 1)}
    (size : V.n = d+1) (miss : ¬ E B V)
    (e : Expanded (xs ++ List.replicate i V) B d ws) :
    Expanded xs B (d+1) ws ∧ hits V ws = hits V xs + i := by
  obtain ⟨vs,rfl,small⟩ := e
  constructor
  · refine ⟨List.replicate i V ++ vs,List.append_assoc ..,?_⟩
    intro W mem
    rcases List.mem_append.mp mem with l|r
    · rw [(List.mem_replicate.mp l).2]
      exact ⟨size.le,miss⟩
    exact ⟨(small W r).1.trans (Nat.le_succ _),(small W r).2⟩
  have none : hits V vs = 0 := by
    apply VectorTag.hits_zero
    intro W mem sub
    have := (ProfileTrees.mono sub).trans (small W mem).1
    omega
  simp [none]

private theorem charge (hz : 16 ≤ z) (hq : q ≤ z*z)
    (budget : mass xs ≤ 3*k+1+q*z) (fit : 3*A.n+9+3*k+weak z ≤ t) :
    3*A.n + mass xs + 3*z + 10 ≤ t := by
  have h := cubic hz
  rw [Nat.add_mul] at h
  have := Nat.mul_le_mul_right z hq
  omega

private theorem update {i u : Nat} {V : Tree 1} (size : V.n = d+1)
    (budget : mass xs ≤ 3*k+1+q*z) (hi : i < z) (hu : z ≤ u) :
    mass (xs ++ List.replicate i V) ≤ 3*k+1+(q+(d+1))*u := by
  rw [VectorTag.mass_append,VectorTag.mass_replicate,size,Nat.add_mul,
    Nat.mul_comm i]
  have := Nat.mul_le_mul_left q hu
  have := Nat.mul_le_mul_left (d+1) (hi.le.trans hu)
  omega

private theorem spaces {u : Nat} (hq : q+(d+1)*(d+1) ≤ z*z) (hu : z ≤ u) :
    q+(d+1)+d*d ≤ u*u := by
  apply le_trans _ (hq.trans (Nat.mul_le_mul hu hu))
  rw [Nat.succ_mul,Nat.mul_succ]
  omega

/-- Use one letter of each size from d down to one. The bound q
accounts for the earlier coordinates, whose copies remain in place
throughout the inner countdowns. -/
theorem vector (a : E A (node f)) (eq : A.n = (node f).n) (marker : E B A)
    (letters : ∀ i : Nat, ∃ V : Tree 1, V.n = i+1 ∧ ¬ E B V)
    (hz : 16 ≤ z) (good : Allowed A xs) (budget : mass xs ≤ 3*k+1+q*z)
    (hq : q+d*d ≤ z*z) (fit : 3*A.n+9+3*k+weak z ≤ t) :
    Run A f t (level d z) (Expanded xs B d) := by
  induction d generalizing t z xs q with
  | zero =>
    rw [level]
    apply row (xs:=xs) eq good _ (by omega) (charge hz (by omega) budget fit)
    exact ⟨[],by simp,by simp⟩
  | succ d ih =>
    obtain ⟨V,size,miss⟩ := letters d
    rw [level]
    have step (i) (hi : i < z) (u) (hu : z ≤ u) (v) (hv : 3*A.n+9+3*k+weak u ≤ v) :
        Run A f v (level d u)
          (fun ws => Expanded xs B (d+1) ws ∧ hits V ws = hits V xs + i) := by
      have ok : Allowed A (xs ++ List.replicate i V) := by
        refine ⟨List.append_ne_nil_of_left_ne_nil good.1 _,?_⟩
        intro W mem
        rcases List.mem_append.mp mem with l|r
        · exact good.2 W l
        rw [(List.mem_replicate.mp r).2]
        exact fun sub => miss (ProfileTrees.law.trans marker sub)
      exact (ih (hz.trans hu) ok (update size budget hi hu) (spaces hq hu) hv).imp
        (fun _ e => record size miss e)
    exact (countdown a eq (grow d) (by omega : 1 ≤ z) fit step).imp (fun _ h => h.1)

#print axioms funded
#print axioms countdown
#print axioms cubic
#print axioms vector
end TreeThree.VectorRun
end
