import TreeThree.VectorRun

/-! The current input sets both the dimension of the next vector and
the range of its first coordinate. A three-vertex tree controls how
often the dimension can be reset. -/
noncomputable section
namespace TreeThree.VectorPlay
open TreeResearch GlobalExchange
open ProfileTrees (E)
open QuadPhase (Trio Play)
open TrioMore (Three triple)
open GuardTriple (gain)
open GoucherRuns (weak weakGrow)
open VectorTag (tag mass hits)
open VectorGrowth (diag seed phases length)
open VectorRun (Allowed Run Expanded)
open RayShape (node bush chain tip)
open MarkerGrowth (iterate)

variable {A B : Tree 1} {m t k x s z : Nat} {f : Fin m → Tree 1}

/-- A path or a fork contained in A, together with trees of every
positive size avoiding that particular marker. -/
theorem marker (big : 3 ≤ A.n) :
    ∃ B : Tree 1, B.n = 3 ∧ E B A ∧ ∀ i : Nat, ∃ V : Tree 1, V.n = i+1 ∧ ¬ E B V := by
  by_cases h : E (bush 2) A
  · refine ⟨bush 2,by simp,h,fun i => ⟨chain i,?_,RayShape.banFork i⟩⟩
    simp [Nat.add_comm]
  have e := TrioNext.reverse (RayShape.pathOf h) (by rw [RayShape.chainSize]; omega)
  have b : E (chain 2) A := ProfileTrees.law.trans (RayShape.chainMono (by omega)) e
  refine ⟨chain 2,by simp,b,fun i => ⟨bush i,?_,RayShape.banPath i⟩⟩
  simp [Nat.add_comm]

private theorem avoid (big : 4 ≤ A.n) (size : B.n = 3) (n : Nat) :
    ∀ V ∈ List.replicate n B, ¬ E A V := by
  intro V mem
  rw [(List.mem_replicate.mp mem).2]
  intro e
  have := ProfileTrees.mono e
  omega

/-- A phase with i copies of the marker may use as many coordinates
as the current input, not just the initial dimension. -/
theorem phase {i : Nat} (a : E A (node f)) (eq : A.n = (node f).n)
    (big : 4 ≤ A.n) (size : B.n = 3) (sub : E B A)
    (letters : ∀ j : Nat, ∃ V : Tree 1, V.n = j+1 ∧ ¬ E B V)
    (hz : 16 ≤ z) (hi : i ≤ k) (fit : 3*A.n+9+3*k+weak z ≤ t) :
    Run A f t (diag z) (fun ws => hits B ws = i) := by
  have miss : ¬ E B tip := by
    intro e
    have := ProfileTrees.mono e
    rw [RayShape.tipSize] at this
    omega
  have good : Allowed A ([tip] ++ List.replicate i B) := by
    refine ⟨List.append_ne_nil_of_left_ne_nil (by simp) _,?_⟩
    intro V mem
    rcases List.mem_append.mp mem with l|r
    · rw [List.mem_singleton.mp l]
      exact fun e => miss (ProfileTrees.law.trans sub e)
    exact avoid big size i V r
  have budget : mass ([tip] ++ List.replicate i B) ≤ 3*k+1+0*z := by
    rw [VectorTag.mass_append,VectorTag.mass_replicate,size,
      show mass [tip] = 1 by simp [mass]]
    omega
  apply (VectorRun.vector a eq sub letters hz good budget (d:=z) (by omega) fit).imp
  rintro ws ⟨vs,rfl,hs⟩
  have tipZero : hits B [tip] = 0 := by
    apply VectorTag.hits_zero
    intro V mem
    rw [List.mem_singleton.mp mem]
    exact miss
  have rest : hits B vs = 0 := VectorTag.hits_zero (fun V mem => (hs V mem).2)
  rw [VectorTag.hits_append,VectorTag.hits_append,VectorTag.hits_self,tipZero,rest]
  omega

/-- Use k marker copies once for the seed, then k-1 through zero
with a new vector each time. Each phase may increase the dimension. -/
theorem launch (a : E A (node f)) (eq : A.n = (node f).n)
    (big : 4 ≤ A.n) (hk : 1 ≤ k) (fit : 3*A.n+40+3*k ≤ t) :
    Run A f t (iterate diag k seed) (fun _ => True) := by
  obtain ⟨B,size,sub,letters⟩ := marker (by omega : 3 ≤ A.n)
  have good : Allowed A (List.replicate k B) :=
    ⟨fun e => by have := (List.replicate_eq_nil_iff B).mp e; omega,avoid big size _⟩
  have first : Run A f t seed (fun ws => hits B ws = k) :=
    VectorRun.row (z:=10) eq good (VectorTag.hits_self B k) (by decide)
      (by rw [VectorTag.mass_replicate,size]; omega)
  have next (v : Nat) (hv : 3*A.n+9+3*k+weak seed ≤ v) :
      Run A f v (iterate diag k seed) (fun ws => hits B ws < k) := by
    have step (i) (hi : i < k) (u) (hu : seed ≤ u) (w) (hw : 3*A.n+9+3*k+weak u ≤ w) :
        Run A f w (diag u) (fun ws => True ∧ hits B ws = 0+i) := by
      exact (phase a eq big size sub letters (VectorGrowth.seedLarge.trans hu) hi.le hw).imp
        (fun _ h => ⟨trivial,h.trans (Nat.zero_add _).symm⟩)
    exact (VectorRun.countdown a eq VectorGrowth.diagGrow hk hv step).imp
      (fun _ h => by simpa using h.2)
  exact (first.follow a eq (by omega : 3*A.n+9+3*k ≤ t) next (B:=B)
    (fun _ _ h m => by rw [h]; exact m)).imp (fun _ _ => trivial)

/-- Insert any run of nonempty extra lists that avoid the initial
tree between the preliminary triples and all the original tag rows. -/
theorem insert {us : List Trio} (ok : Play s us) (hz : 12 ≤ z)
    (fit : 3*x+6+s ≤ t)
    (makeRun : ∀ A : Tree 1, A.n = x+1 → ∀ {d : Nat} (f : Fin d → Tree 1),
      E A (node f) → A.n = (node f).n → Run A f (t+us.length) z (fun _ => True)) :
    4*iterate gain (weak x) z+6 ≤ triple t := by
  obtain ⟨vs,leg,_,len⟩ := (peakSpec (x+1) (fun _ : Tree 1 => True)).1
  change vs.length = weak x at len
  have long := weakGrow x
  cases vs with
  | nil => rw [List.length_nil] at len; omega
  | cons A vs =>
    have full : A.n = x+1 := by
      have b := leg.1
      by_contra ne
      have e := GuardPrefix.extend leg (t:=x+1) (by omega) le_rfl
      have c := (peakSpec (x+1) (fun _ : Tree 1 => True)).2 _ e (fun _ _ => trivial)
      change (RayShape.up A :: A :: vs).length ≤ weak x at c
      rw [List.length_cons,len] at c
      omega
    have safe : ∀ T ∈ A::vs, GuardPair.Safe A T := by
      intro T m
      rcases List.mem_cons.mp m with rfl|u
      · exact Or.inl rfl
      exact Or.inr (leg.2.1 _ u)
    obtain ⟨d,f,a,_,eq⟩ := RayShape.split A
    let front := us.map (GuardPrefix.wrap A)
    have count : front.length = us.length := List.length_map _
    have pre : Play t front := GuardPrefix.pack ok (by omega)
    obtain ⟨xs,mid,low,seen⟩ := makeRun A full f a eq
    rw [←count] at mid
    have both : Play t (front++xs) := by
      apply DecimalExchange.join pre mid
      intro p m q n
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      obtain ⟨_,good,u,_⟩ := seen _ n
      exact GraftRows.clear u (VectorTag.barrier eq good.2)
    have rich := GuardWidth.times hz
    obtain ⟨ys,after,out,used⟩ := GuardTriple.blocks (y:=z)
      (t:=t+(front++xs).length) leg safe (by rw [len]; omega)
      (by omega) (by rw [List.length_append]; omega)
    have all : Play t ((front++xs)++ys) := by
      apply DecimalExchange.join both after
      intro p m q n e
      obtain ⟨W,h,v,c,rfl⟩ := used _ n
      rcases List.mem_append.mp m with l|r
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
        exact GuardPrefix.separate (safe _ h) c e
      obtain ⟨_,good,u,_⟩ := seen _ r
      exact VectorTag.last a eq good.1 (safe _ h) (GraftRows.reflects u ⟨v,c,rfl⟩
        (fun _ => GuardPair.reject (safe _ h)) e)
    have allow : ∀ p ∈ (front++xs)++ys, Three p := by
      intro p m
      rcases List.mem_append.mp m with l|r
      · rcases List.mem_append.mp l with pre|row
        · obtain ⟨w,_,rfl⟩ := List.mem_map.mp pre
          exact fun i => GuardPair.forkBig A (w i)
        obtain ⟨_,_,⟨_,_,rfl⟩,_⟩ := seen _ row
        exact GuardTriple.allow _ _ _
      obtain ⟨_,_,_,_,rfl⟩ := used _ r
      exact GuardTriple.allow _ _ _
    rw [len] at out
    exact out.trans ((show ys.length ≤ ((front++xs)++ys).length by
      rw [List.length_append]; omega).trans ((TrioMore.tripleSpec t).2 _ all allow))

theorem bound {us : List Trio} (ok : Play s us) (hx : 3 ≤ x) (hk : 1 ≤ k)
    (fit : 3*x+6+s ≤ t) (paid : 3*(x+1)+40+3*k ≤ t+us.length) :
    4*iterate gain (weak x) (iterate diag k seed)+6 ≤ triple t := by
  have large := VectorGrowth.seedLarge.trans (VectorGrowth.advance VectorGrowth.diagGrow k seed)
  apply insert ok (by omega) fit
  intro A full d f a eq
  exact launch a eq (by omega) hk (by omega)

theorem actual : 4*length+6 ≤ triple Trio.initial := by
  obtain ⟨us,ok,len⟩ := GuardPrefix.seed
  exact bound (x:=GuardPrefix.index) (k:=phases) ok (by decide) (by decide) (by decide)
    (by rw [List.length_cons,len,WeakExact.value]; decide)

#print axioms marker
#print axioms phase
#print axioms launch
#print axioms insert
#print axioms bound
#print axioms actual
end TreeThree.VectorPlay
end
