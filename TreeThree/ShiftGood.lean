import TreeThree.RowUnit

/-! The shifted and unmarked codes satisfy all exclusions through
the two blue leaves, in either order of the fourth moves. -/
namespace TreeThree.ShiftGood
open NativeBranches FundingShapes EJ
open Shift (Clean Payload Mark shape)
open T5 (Setup Good arms frame high)
open Small (hit)
open SixClass (twoSides)

variable {p q Y : Small.Bi} {z w A X a y : Bi} {n : Nat} {xs : Fin n → Bi}

private theorem green (h : ¬ Has A) : Good a A := by
  have g := DModel.limitedGreen h
  exact ⟨g.1,g.2.1,fun e => h (into (hasRoot _) e)⟩

private theorem up (z : Bi) : Enters z (unary C z) :=
  rootChild (a:=fun _ : Fin 1 => z) 0

private theorem finish (g : DGoal.Eligible p (real X))
    (five : ¬ Enters (unary B y) X) (six : ¬ Enters (high z) X)
    (seven : ¬ Enters (twoSides z 0 0) X) :
    Seven.permit hit p (real (unary B y)) z 0 0 (real X) :=
  ⟨⟨⟨g,fun e => five ((NativeBranches.exact ..).mpr e)⟩,
    fun e => six ((NativeBranches.exact ..).mpr e)⟩,
    fun e => seven ((NativeBranches.exact ..).mpr e)⟩

private def SafeArm (z A : Bi) := Enters z A → A.nodes.length ≤ 4

private theorem below (s : Setup p q a z y) (g : DGoal.Eligible p (real X))
    (h : SafeArm z X) : Seven.permit hit p (real (unary B y)) z 0 0 (real X) := by
  have no {T : Bi} (mark : Enters z T) (large : 4 < T.nodes.length) (e : Enters T X) : False :=
    Nat.not_le_of_lt large ((EChain.mono e).trans (h (into mark e)))
  apply finish g
  · exact no s.contains (by rw [s.long]; decide)
  · exact no (T:=high z) (into (up z) (up _)) (by rw [high,T5.unarySize,T5.unarySize,s.size]; decide)
  exact no (T:=twoSides z 0 0) (MixedOrder.main _) (by rw [SixClass.twoSize s.size]; decide)

private theorem row (s : Setup p q a z y) (clear : ∀ i, ¬ Has (xs i))
    (good : Good a A) (limit : SafeArm z A) :
    Seven.permit hit p (real (unary B y)) z 0 0 (real (frame z (arms A xs))) := by
  have side (i : Fin (n+1+1)) :
      Good a (arms z (arms A xs) i) ∧ SafeArm z (arms z (arms A xs) i) := by
    cases i using Fin.cases with
    | zero => exact ⟨s.tag,fun _ => s.size.le⟩
    | succ i =>
      cases i using Fin.cases with
      | zero => exact ⟨good,limit⟩
      | succ i => exact ⟨green (clear i),fun e => (clear i (into s.blue e)).elim⟩
  have g := (T5.readyAt s (Good.node (fun i => (side i).1))
    (MixedOrder.main (arms A xs))).1
  have no {T : Bi} (mark : Enters z T) (large : 4 < T.nodes.length) (i : Fin (n+1+1))
      (e : Enters T (arms z (arms A xs) i)) : False :=
    Nat.not_le_of_lt large ((EChain.mono e).trans ((side i).2 (into mark e)))
  apply finish g
  · intro e
    rcases (constructorLaw ..).mp e with ⟨bad,_⟩|⟨i,dive⟩
    · contradiction
    exact no s.contains (by rw [s.long]; decide) i dive
  · intro e
    rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨i,dive⟩
    · exact no (up z) (by rw [T5.unarySize,s.size]; decide) (f 0) (sub 0)
    exact no (T:=high z) (into (up z) (up _)) (by rw [high,T5.unarySize,T5.unarySize,s.size]; decide) i dive
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · obtain ⟨g,h,t⟩ := MixedOrder.cancel (z:=z)
      (xs:=fun i : Fin 2 => if i=0 then leaf B else leaf B) (ys:=arms A xs)
      ⟨f,fun {_ _} => inj _ _,sub⟩
    have fixed (j : Fin (n+1)) (b : Has (arms A xs j)) : j = 0 := by
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact (clear j b).elim
    exact absurd (h ((fixed _ (t 0)).trans (fixed _ (t 1)).symm)) (by decide)
  exact no (T:=twoSides z 0 0) (MixedOrder.main _)
    (by rw [SixClass.twoSize s.size]; decide) i dive

private theorem shifted (s : Setup p q a (unary B w) y) (hw : Payload w)
    (other : ∀ {A}, Clean A → Good a A) (x : Mark) :
    Seven.permit hit p (real (unary B y)) (unary B w) 0 0 (real (shape w true x)) := by
  cases x with
  | root => exact below s (T5.readyAt s s.tag (EChain.self _)).1 (fun _ => s.size.le)
  | plain xs clear =>
    exact row s clear (green hw.clear) (fun e => (hw.clear (into s.blue e)).elim)
  | side xs clear A _ clean =>
    exact row s clear (other clean) (fun e => (clean.avoid hw e).elim)
  | twin xs clear => exact row s clear s.tag (fun _ => s.size.le)

private theorem unmarked (s : Setup p q a (unary B w) y) (g : Good a A)
    (free : ¬ Enters (unary B w) A) :
    Seven.permit hit p (real (unary B y)) (unary B w) 0 0 (real (Greens.low A)) :=
  below s (GreensLow.good s g) (fun e => (GreensLow.avoid s free e).elim)

theorem valid (r : Shift.Order p Y w) (x : Mark) :
    Seven.permit hit p Y (unary B w) 0 0 (real (shape w true x)) := by
  have h := r.payload
  rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact shifted T5.chain h (fun c => c.1) x
  exact shifted T5.stars h (fun c => c.2) x

theorem low (r : Shift.Order p Y w) (c : Clean A) :
    Seven.permit hit p Y (unary B w) 0 0 (real (Greens.low A)) := by
  have free := c.avoid r.payload
  rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact unmarked T5.chain c.1 free
  exact unmarked T5.stars c.2 free

theorem unitClean (c : Clean A) : Clean (unary C A) :=
  ⟨Good.node (cs:=fun _ : Fin 1 => A) (fun _ => c.1),
    Good.node (cs:=fun _ : Fin 1 => A) (fun _ => c.2)⟩

private theorem unit (s : Setup p q a (unary B w) y) (hw : Payload w)
    (other : ∀ {A}, Clean A → Good a A) (x : Mark) :
    Seven.permit hit p (real (unary B y)) (unary B w) 0 0 (real (Shift.unitShape w x)) := by
  cases x with
  | root => exact below s (T5.readyAt s s.tag (EChain.self _)).1 (fun _ => s.size.le)
  | plain xs clear => exact row s clear (T5Short.leafGood s) (fun _ => by decide)
  | side xs clear A _ clean =>
    have c := unitClean clean
    exact row s clear (other c) (fun e => (c.avoid hw e).elim)
  | twin xs clear => exact row s clear s.tag (fun _ => s.size.le)

theorem unitValid (r : Shift.Order p Y w) (x : Mark) :
    Seven.permit hit p Y (unary B w) 0 0 (real (Shift.unitShape w x)) := by
  have h := r.payload
  rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact unit T5.chain h (fun c => c.1) x
  exact unit T5.stars h (fun c => c.2) x

theorem unitLow (r : Shift.Order p Y w) (c : Clean A) (m : Has A) :
    Seven.permit hit p Y (unary B w) 0 0 (real (unary C A)) := by
  have tag := into m (up A)
  have g := unitClean c
  have free := g.avoid r.payload
  rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact below T5.chain (T5Short.eligible T5.chain tag g.1) (fun e => (free e).elim)
  exact below T5.stars (T5Short.eligible T5.stars tag g.2) (fun e => (free e).elim)

/-- The extra green root preserves the requirement that the input
already contains blue. -/
theorem unitLowIff (r : Shift.Order p Y w) (c : Clean A) :
    Seven.permit hit p Y (unary B w) 0 0 (real (unary C A)) ↔ Has A := by
  refine ⟨?_,unitLow r c⟩
  intro ok
  have h := ok.1.1.1.1
  have m : Has (unary C A) := into (DModel.mark h)
    ((NativeBranches.exact ..).mpr (DModel.original h).2)
  obtain ⟨_,b⟩ := hasNode.mp m
  exact b

#print axioms unitValid
#print axioms unitLow
#print axioms unitLowIff
#print axioms valid
#print axioms low
end TreeThree.ShiftGood
