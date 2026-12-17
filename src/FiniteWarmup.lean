import FamilyNative
import ColourWarmup

/-! Quantitative monochromatic reserve and comparison-reflecting suffix replay.
The cubic exponent cost is paid by exactly the two verified fan phases. -/
namespace FiniteWarmup

variable {q : Nat}

open TreeResearch NativeBranches NativeComb CompilerMarkers ColourReserve

def multiplier (J : Nat) := (J+3)^(8*J^2)

private theorem linearQuarter (J : Nat) (big : 64≤J) : J≤2^(J/4) := by
  have h (k : Nat) : 4*(k+5)+4≤2^(k+5) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+5=(k+5)+1 by omega,Nat.pow_succ]; omega
  have a := h (J/4-5)
  rw [show J/4-5+5=J/4 by omega] at a
  omega

theorem polyExp (J : Nat) (large : 64≤J) : J*(8*J^2+1)≤2^(J-8) := by
  have positive : 0<J^2 := Nat.pow_pos (by omega)
  calc J*(8*J^2+1) ≤ J*(16*J^2) := Nat.mul_le_mul_left _ (by omega)
       _ = 16*J^3 := by rw [Nat.pow_succ J 2]; ac_rfl
       _ ≤ 16*(2^(J/4))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (linearQuarter _ large) _)
       _ = 2^(4+J/4*3) := by rw [Nat.pow_add,Nat.pow_mul]
       _ ≤ 2^(J-8) := Nat.pow_le_pow_right (by decide) (by omega)

theorem pays {J j e : Nat} (large : 64≤J) (upper : j≤J) (excess : J-8≤e) :
    multiplier J*(j+2)≤2^(2^(e+2)) := by
  let d := PairCode.ar J
  have limit : d≤2^J := ColourWarmup.baseExp J (by omega)
  have fac : j+2≤d := by dsimp [d,PairCode.ar]; omega
  have prod := Nat.mul_le_mul_left (d^(8*J^2)) fac
  change d^(8*J^2)*(j+2)≤_
  calc _ ≤ d^(8*J^2+1) := by simpa only [Nat.pow_succ] using prod
       _ ≤ (2^J)^(8*J^2+1) := Nat.pow_le_pow_left limit _
       _ = 2^(J*(8*J^2+1)) := (Nat.pow_mul ..).symm
       _ ≤ 2^(2^(e+2)) := Nat.pow_le_pow_right (by decide) (Nat.le_trans (polyExp J large)
           (Nat.pow_le_pow_right (by decide) (by omega)))

theorem warmup {J j W : Nat} (large : 64≤J) (upper : j≤J) (fund : 2*J≤W) :
    ∃ xs : List (TreeResearch.Tree 1), TreeLegal W xs ∧ multiplier J*(j+2)≤W+xs.length ∧
      ∀ T∈xs, Nonempty (Embedding (real (marker (PairCode.ar J+1) 1)) T) := by
  let d := PairCode.ar J
  let e := W-(1+d+4)
  have big : 2≤d := by dsimp [d,PairCode.ar]; omega
  have start : 1+d+4+e=W := by dsimp [e,d,PairCode.ar]; omega
  have excess : J-8≤e := by dsimp [e,d,PairCode.ar]; omega
  obtain ⟨xs,good,clock,rep⟩ := phase 1 d e big
  rw [start] at good clock
  let e' := W+xs.length-(d+4)
  have power : 2≤2^(e+2) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤e+2)
  have next : 0+d+4+e'=W+xs.length := by dsimp [e']; omega
  have eq : e'+2=2^(e+2) := by dsimp [e']; omega
  obtain ⟨ys,ok,last,one⟩ := phase 0 d e' big
  rw [next,eq] at last; rw [next] at ok
  refine ⟨xs++ys,DecimalExchange.join good ok ?_,?_,?_⟩
  · intro T ht U hu cmp
    obtain ⟨v,rfl⟩ := rep T ht
    obtain ⟨w,rfl⟩ := one U hu
    exact separate big v w ((NativeBranches.exact ..).mpr cmp)
  · have cost := pays (j:=j) large upper excess
    simp only [List.length_append]; omega
  · intro T ht
    rcases List.mem_append.mp ht with a|b
    · obtain ⟨v,rfl⟩ := rep T a
      exact (NativeBranches.exact ..).mp (compose (markerInFan d v) (MarkerRank.intoStem 1 (fan d v)))
    · obtain ⟨v,rfl⟩ := one T b
      exact (NativeBranches.exact ..).mp (markerInFan d v)

theorem replay {J j : Nat} (large : 64≤J) (palette : q≤J) (p : Fin q → TreeResearch.Tree q)
    (pureP : ∀ k v, (p k).colour v=k) (size : ∀ k, (p k).n≤J)
    (xs : List (TreeResearch.Tree q)) (valid : TreeLegal (j+1) xs)
    (avoids : ∀ x∈xs, ∀ k, ¬Nonempty (Embedding (p k) x)) :
    ∃ ys : List (TreeResearch.Tree 1), TreeLegal (multiplier J*(j+2)) ys ∧
      ys.length=multiplier J*xs.length ∧
      ∀ U∈ys, ¬Nonempty (Embedding (real (marker (PairCode.ar J+1) 1)) U) := by
  let Allowed := {x : TreeResearch.Tree q // ∀ k, ¬Nonempty (Embedding (p k) x)}
  let code (x : Allowed) := FamilyNative.code J p x.val
  let block (x : Allowed) := BinaryFunding.variants (code x) (multiplier J)
  obtain ⟨root,cap,reflect⟩ := FamilyNative.compiler large palette p pureP size
  obtain ⟨rs,map,good⟩ := BinaryFunding.convert valid avoids
  have h := CompilerCore.blockReplay (R:=fun x y : Allowed => Nonempty (Embedding x.val y.val))
    (S:=fun x y : TreeResearch.Tree 1 => Nonempty (Embedding x y)) (cost:=fun x => x.val.n)
    (mass:=TreeResearch.Tree.n) (multiplier J) block (fun x => BinaryFunding.width ..) (by
      intro x i fits
      apply BinaryFunding.legal
      have bound : (code x).nodes.length≤multiplier J*x.val.n := (cap x.val).2
      change x.val.n≤i at fits
      have more := Nat.mul_le_mul_left (multiplier J) fits
      rw [Nat.mul_succ]; omega) (by
      intro x y A aa B bb cmp
      obtain ⟨u,_,rfl⟩ := BinaryFunding.members aa
      obtain ⟨v,_,rfl⟩ := BinaryFunding.members bb
      have dive := compose (MarkerRank.intoStem u (code x)) ((NativeBranches.exact ..).mpr cmp)
      obtain ⟨cs,eq⟩ := root x.val
      change Enters (FamilyNative.code J p x.val) (MarkerRank.stem v (code y)) at dive
      rw [eq] at dive
      have low := ColourWarmup.peel (by omega : 1≤J) cs _ v dive
      rw [←eq] at low
      exact reflect x.val y.val x.property y.property ((NativeBranches.exact ..).mp low)) good
  have count := congrArg List.length map; simp only [List.length_map] at count
  refine ⟨rs.flatMap block,h.1,by rw [h.2,count],?_⟩
  intro U hu
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hu
  obtain ⟨n,_,rfl⟩ := BinaryFunding.members hx
  exact fun e => PairNative.stemDegree (d:=FamilyCode.ar J) (by dsimp [FamilyCode.ar]; omega) n (cap x.val).1 ((NativeBranches.exact ..).mpr e)

#print axioms warmup
#print axioms replay
end FiniteWarmup
