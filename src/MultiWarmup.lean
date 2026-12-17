import MultiNative
import ColourWarmup

/-! q-colour replay into the one-colour game and the funding inequality
(Claude, independent track). `warmupTo` is `ColourWarmup.warmup` with an arbitrary
target in place of the two-colour multiplier. -/
namespace MultiWarmup
open TreeResearch NativeBranches NativeComb CompilerMarkers ColourReserve

def multiplier (q J : Nat) := (MultiCode.ar J)^(3*(q*J)+8)

theorem cubeExp (J : Nat) (large : 64≤J) : 4*(J*(J*J))≤2^(J-6) := by
  obtain ⟨n,rfl⟩ : ∃ n, J=64+n := ⟨J-64,by omega⟩
  induction n with
  | zero => decide
  | succ n ih =>
    let j := 64+n
    have h : 4*(j*(j*j))≤2^(j-6) := ih (by omega)
    change 4*((j+1)*((j+1)*(j+1)))≤2^(j+1-6)
    rw [show j+1-6=j-6+1 by omega,Nat.pow_succ]
    have e0 : (j+1)*(j+1)=j*j+2*j+1 := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]; omega
    have c : j*(2*j)=2*(j*j) := Nat.mul_left_comm j 2 j
    have e1 : (j+1)*(j*j+2*j+1)=j*(j*j)+3*(j*j)+3*j+1 := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,c]; omega
    have g1 : 64*(j*j)≤j*(j*j) := Nat.mul_le_mul_right (j*j) (by omega)
    have g2 : 64*j≤j*j := Nat.mul_le_mul_right j (by omega)
    rw [e0,e1]; omega

theorem baseExp (J : Nat) (large : 3≤J) : J+3≤2^J := ColourWarmup.baseExp J large

theorem pays {q J j e : Nat} (large : 64≤J) (upper : j≤J) (colours : q≤J) (excess : J-8≤e) :
    multiplier q J*(j+2)≤2^(2^(e+2)) := by
  let d := MultiCode.ar J
  have limit : d≤2^J := baseExp J (by omega)
  have fac : j+2≤d := by dsimp [d,MultiCode.ar]; omega
  have prod := Nat.mul_le_mul_left (d^(3*(q*J)+8)) fac
  have qJ : q*J≤J*J := Nat.mul_le_mul_right J colours
  have lin : J*(3*(q*J)+9)≤J*(3*(J*J)+9) := Nat.mul_le_mul_left J (by omega)
  have dist : J*(3*(J*J)+9)=3*(J*(J*J))+9*J := by
    rw [Nat.mul_add,Nat.mul_left_comm J 3 (J*J),Nat.mul_comm J 9]
  have sq : 64*J≤J*J := Nat.mul_le_mul_right J large
  have sm : 9*J≤J*(J*J) := by
    have := Nat.mul_le_mul_left J (show 9≤J*J by omega)
    rw [Nat.mul_comm J 9] at this; exact this
  have cube := cubeExp J large
  change d^(3*(q*J)+8)*(j+2)≤_
  calc _ ≤ d^(3*(q*J)+8+1) := by simpa only [Nat.pow_succ] using prod
       _ ≤ (2^J)^(3*(q*J)+9) := Nat.pow_le_pow_left limit _
       _ = 2^(J*(3*(q*J)+9)) := (Nat.pow_mul ..).symm
       _ ≤ 2^(2^(e+2)) := Nat.pow_le_pow_right (by decide)
           (Nat.le_trans (show J*(3*(q*J)+9)≤2^(J-6) by omega) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem warmupTo {J W N : Nat} (large : 64≤J) (fund : 2*J≤W)
    (target : N≤2^(2^(W-(1+MultiCode.ar J+4)+2))) :
    ∃ xs : List (TreeResearch.Tree 1), TreeLegal W xs ∧ N≤W+xs.length ∧
      ∀ T∈xs, Nonempty (Embedding (real (marker (MultiCode.ar J+1) 1)) T) := by
  let d := MultiCode.ar J
  let e := W-(1+d+4)
  have big : 2≤d := by dsimp [d,MultiCode.ar]; omega
  have start : 1+d+4+e=W := by dsimp [e,d,MultiCode.ar]; omega
  have excess : J-8≤e := by dsimp [e,d,MultiCode.ar]; omega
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
  · have tg : N≤2^(2^(e+2)) := target
    simp only [List.length_append]; omega
  · intro T ht
    rcases List.mem_append.mp ht with a|b
    · obtain ⟨v,rfl⟩ := rep T a
      exact (NativeBranches.exact ..).mp (compose (markerInFan d v) (MarkerRank.intoStem 1 (fan d v)))
    · obtain ⟨v,rfl⟩ := one T b
      exact (NativeBranches.exact ..).mp (markerInFan d v)

theorem replay {q J j : Nat} (large : 64≤J) (p : Fin q → TreeResearch.Tree q)
    (pureP : ∀ k v, (p k).colour v=k) (size : ∀ k, (p k).n≤J)
    (xs : List (TreeResearch.Tree q)) (valid : TreeLegal (j+1) xs)
    (avoids : ∀ x∈xs, ∀ k, ¬Nonempty (Embedding (p k) x)) :
    ∃ ys : List (TreeResearch.Tree 1), TreeLegal (multiplier q J*(j+2)) ys ∧
      ys.length=multiplier q J*xs.length ∧
      ∀ U∈ys, ¬Nonempty (Embedding (real (marker (MultiCode.ar J+1) 1)) U) := by
  let Allowed := {x : TreeResearch.Tree q // ∀ k, ¬Nonempty (Embedding (p k) x)}
  let code (x : Allowed) := MultiNative.code J p x.val
  let block (x : Allowed) := BinaryFunding.variants (code x) (multiplier q J)
  obtain ⟨root,cap,reflect⟩ := MultiNative.lemma2 large p pureP size
  obtain ⟨rs,map,good⟩ := BinaryFunding.convert valid avoids
  have h := CompilerCore.blockReplay (R:=fun x y : Allowed => Nonempty (Embedding x.val y.val))
    (S:=fun x y : TreeResearch.Tree 1 => Nonempty (Embedding x y)) (cost:=fun x => x.val.n)
    (mass:=TreeResearch.Tree.n) (multiplier q J) block (fun x => BinaryFunding.width ..) (by
      intro x i fits
      apply BinaryFunding.legal
      have bound : (code x).nodes.length≤multiplier q J*x.val.n := (cap x.val).2
      change x.val.n≤i at fits
      have more := Nat.mul_le_mul_left (multiplier q J) fits
      rw [Nat.mul_succ]; omega) (by
      intro x y A aa B bb cmp
      obtain ⟨u,_,rfl⟩ := BinaryFunding.members aa
      obtain ⟨v,_,rfl⟩ := BinaryFunding.members bb
      have dive := compose (MarkerRank.intoStem u (code x)) ((NativeBranches.exact ..).mpr cmp)
      obtain ⟨cs,eq⟩ := root x.val
      change Enters (MultiNative.code J p x.val) (MarkerRank.stem v (code y)) at dive
      rw [eq] at dive
      have low := ColourWarmup.peel (by omega : 1≤J) cs _ v dive
      rw [←eq] at low
      exact reflect x.val y.val x.property y.property ((NativeBranches.exact ..).mp low)) good
  have count := congrArg List.length map; simp only [List.length_map] at count
  refine ⟨rs.flatMap block,h.1,by rw [h.2,count],?_⟩
  intro U hu
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hu
  obtain ⟨n,_,rfl⟩ := BinaryFunding.members hx
  exact fun e => PairNative.stemDegree (by dsimp [MultiCode.ar]; omega) n (cap x.val).1 ((NativeBranches.exact ..).mpr e)
#print axioms cubeExp
#print axioms pays
#print axioms warmupTo
#print axioms replay
end MultiWarmup
