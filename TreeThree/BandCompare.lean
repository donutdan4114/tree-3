import TreeThree.BandGrowth

/-!
A rank-two step on a sufficiently large input covers any one stage of
the segment cascade. Rank three allows enough such steps to include
the final monochromatic history.
-/
namespace TreeThree.Band
open GoucherRuns
open MarkerGrowth (iterate)
open Spine (N)
open Segment (F G liftRule cascade count)

private structure Increasing (g : Nat → Nat) : Prop where
  gain : ∀ x, x ≤ g x
  mono : ∀ {x y}, x ≤ y → g x ≤ g y

private theorem later {g : Nat → Nat} (hg : Increasing g) (n x : Nat) :
    x ≤ iterate g n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih => exact (hg.gain x).trans (ih (g x))

private theorem iterLe {g : Nat → Nat} (hg : Increasing g) {k l x y : Nat}
    (h : k ≤ l) (xy : x ≤ y) : iterate g k x ≤ iterate g l y := by
  induction k generalizing l x y with
  | zero => exact xy.trans (later hg l y)
  | succ k ih =>
    cases l with
    | zero => contradiction
    | succ l =>
      rw [iterate,iterate]
      exact ih (Nat.le_of_succ_le_succ h) (hg.mono xy)

private def Raises (u : (Nat → Nat) → Nat → Nat) : Prop :=
  ∀ {g}, Increasing g → Increasing (u g) ∧ ∀ x, 1 ≤ x → g x ≤ u g x

section
variable {u : (Nat → Nat) → Nat → Nat} {g : Nat → Nat}

private theorem goodTimes (hu : Raises u) (hg : Increasing g) (k : Nat) :
    Increasing (times u g k) := by
  induction k with
  | zero => exact hg
  | succ k ih => exact (hu ih).1

private theorem timesLe (hu : Raises u) (hg : Increasing g) {k l x : Nat}
    (h : k ≤ l) (hx : 1 ≤ x) : times u g k x ≤ times u g l x := by
  induction l with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ l ih =>
    rcases Nat.lt_or_eq_of_le h with lt|rfl
    · exact (ih (Nat.le_of_lt_succ lt)).trans ((hu (goodTimes hu hg l)).2 x hx)
    · exact Nat.le_refl _

end

private theorem raisesOp (d : Nat) : Raises (op d) := by
  induction d with
  | zero =>
    intro g hg
    exact ⟨⟨fun x => later hg x x, fun {_ _} xy => iterLe hg xy xy⟩,
      fun x hx => iterLe hg hx (Nat.le_refl x)⟩
  | succ d ih =>
    intro g hg
    refine ⟨⟨fun x => (goodTimes ih hg x).gain x, ?_⟩,
      fun x hx => timesLe ih hg (Nat.zero_le x) hx⟩
    intro x y xy
    by_cases h : y = 0
    · rw [show x = y by omega]
    exact ((goodTimes ih hg x).mono xy).trans (timesLe ih hg xy (by omega))

private theorem opLe {g : Nat → Nat} (hg : Increasing g) {d e x : Nat}
    (h : d ≤ e) (hx : 1 ≤ x) : op d g x ≤ op e g x := by
  induction e with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ e ih =>
    rcases Nat.lt_or_eq_of_le h with lt|rfl
    · exact (ih (Nat.le_of_lt_succ lt)).trans (timesLe (raisesOp e) hg hx hx)
    · exact Nat.le_refl _

private theorem base (g : Nat → Nat) (k : Nat) :
    times (op 0) g k = liftRule g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    rw [times,ih,op,liftRule]

private theorem layer (j : Nat) : times (op 1) weak j = F j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    rw [times,ih]
    exact congrFun (base (F j) x) x

private theorem goodWeak : Increasing weak :=
  ⟨fun x => (weakGrow x).le, fun {_ _} xy => Spine.mono 0 xy⟩

private noncomputable def V := op 2 weak
private noncomputable def E := op 0 V

private theorem goodV : Increasing V := (raisesOp 2 goodWeak).1
private theorem goodE : Increasing E := (raisesOp 0 goodV).1

private theorem weakLe (x : Nat) : weak x ≤ V x := by
  cases x with
  | zero => exact Nat.le_refl _
  | succ x => exact (raisesOp 2 goodWeak).2 _ (by omega)

private theorem bigV (x : Nat) : x < V x := (weakGrow x).trans_le (weakLe x)

private theorem stage {j x y : Nat} (xy : x ≤ y) (size : 4 ≤ y) (rank : j+1 ≤ y) :
    G j 4 x ≤ V y := by
  have h : Increasing (F j) := layer j ▸ goodTimes (raisesOp 1) goodWeak j
  calc
    G j 4 x = times (op 0) (F j) 4 x := by rw [base]; rfl
    _ ≤ times (op 0) (F j) 4 y := (goodTimes (raisesOp 0) h 4).mono xy
    _ ≤ times (op 0) (F j) y y := timesLe (raisesOp 0) h size (by omega)
    _ = times (op 1) weak (j+1) y := by rw [times,layer]; rfl
    _ ≤ V y := timesLe (raisesOp 1) goodWeak rank (by omega)

private theorem cover {r x y : Nat} (xy : x ≤ y) (size : 4 ≤ y) (rank : r+1 ≤ y) :
    cascade r x ≤ iterate V (r+1) y := by
  induction r generalizing x y with
  | zero => exact stage xy size rank
  | succ r ih =>
    have vy := bigV y
    exact ih (stage xy size rank) (by omega) (by omega)

private theorem append (g : Nat → Nat) (k l x : Nat) :
    iterate g (k+l) x = iterate g l (iterate g k x) := by
  induction k generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    exact ih (g x)

private theorem twice (x : Nat) : x+x ≤ E x := iterGrow V bigV x x

private theorem twoSteps (lo : 8 ≤ N) : cascade N N ≤ E (E N) := by
  have start := bigV N
  have bound : cascade N N ≤ iterate V (N+2) N :=
    cover start.le (by omega) start
  rw [append] at bound
  have length := twice N
  exact bound.trans (iterLe goodV (show 2 ≤ E N by omega) (Nat.le_refl (E N)))

private theorem eight (lo : 8 ≤ N) : count + weak count < iterate E 8 N := by
  have upper : f 6 ≤ 6*N+5 := by unfold N; omega
  have start := Segment.cascade_ge N N (by omega)
  have n := Segment.F_ge N N (by omega)
  have price : count ≤ 10*cascade N N := by unfold count; omega
  have two := twoSteps lo
  have a := twice (E (E N))
  have b := twice (E (E (E N)))
  have c := twice (E (E (E (E N))))
  have d := twice (E (E (E (E (E N)))))
  have main : count ≤ iterate E 6 N := by
    simp only [iterate]
    omega
  have p := later goodE 6 N
  have tail := ((goodWeak.mono main).trans (weakLe _)).trans
    ((raisesOp 0 goodV).2 (iterate E 6 N) (by omega))
  have strict := weakGrow count
  have last := twice (E (iterate E 6 N))
  change count + weak count < E (E (iterate E 6 N))
  change weak count ≤ E (iterate E 6 N) at tail
  omega

theorem beatsSegment : Segment.count + weak Segment.count < op Spine.N weak Spine.N := by
  have lo : 8 ≤ N := (weakGrow 8).le.trans Spine.seed
  have pos : 1 ≤ N := by omega
  have two : 2 ≤ N := by omega
  calc
    count + weak count < iterate E 8 N := eight lo
    _ ≤ iterate E N N := iterLe goodE lo (Nat.le_refl _)
    _ ≤ op 1 V N := timesLe (raisesOp 0) goodV two pos
    _ ≤ op 2 V N := opLe goodV (by decide) pos
    _ ≤ op 3 weak N := timesLe (raisesOp 2) goodWeak two pos
    _ ≤ op N weak N := opLe goodWeak (by omega) pos

/-- Two applications at the level of functions include x iterations
of the first resulting function on the numerical input x. -/
noncomputable def twiceRank (d : Nat) := op d (op d weak)

theorem repeatLe {d p x : Nat} (hx : 1 ≤ x) (le : p ≤ x) :
    iterate (op d weak) p p ≤ twiceRank d x :=
  (iterLe (raisesOp d goodWeak).1 le le).trans
    (opLe (raisesOp d goodWeak).1 (Nat.zero_le d) hx)

theorem stepLe (d x : Nat) (hx : 1 ≤ x) : op d weak x ≤ twiceRank d x :=
  (raisesOp d (raisesOp d goodWeak).1).2 x hx

theorem stepRise (d x : Nat) (hx : 1 ≤ x) : x ≤ twiceRank d x :=
  (raisesOp d goodWeak).1.gain x |>.trans (stepLe d x hx)

private theorem rankOne (x : Nat) : op 1 weak x = Spine.H x := by
  have eq (k : Nat) : times (op 0) weak k = Spine.D k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext y
      rw [times,ih,op,Spine.D]
  exact congrFun (eq x) x

theorem towersLe {d x : Nat} (hd : 1 ≤ d) (hx : 3 ≤ x) (k : Nat) :
    iterate Spine.twos k x ≤ iterate (op d weak) k x := by
  suffices ∀ y, x ≤ y → iterate Spine.twos k x ≤ iterate (op d weak) k y from
    this x (Nat.le_refl _)
  induction k generalizing x with
  | zero => exact fun _ le => le
  | succ k ih =>
    intro y xy
    have bigger := Spine.taller x
    apply ih (x:=Spine.twos x) (by omega)
    calc
      Spine.twos x ≤ Spine.D 1 x := Spine.towerBelow x hx
      _ ≤ Spine.D y x := Spine.level (by omega) (by omega)
      _ ≤ Spine.D y y := Spine.mono y xy
      _ = op 1 weak y := (rankOne y).symm
      _ ≤ op d weak y := opLe goodWeak hd (by omega)

#print axioms beatsSegment
#print axioms repeatLe
end TreeThree.Band
