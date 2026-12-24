import TreeThree.MixCode

/-! Every early triple in a longest play must have three nonbinary arms.
The total cost bound for forced membership can be chosen independently
of the size limit on a single binary arm. -/
noncomputable section
namespace TreeThree.OneArm
open TreeResearch GlobalExchange
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
open TrioNext (Opt)
open TrioMore (Three triple)
open BinaryNative (star)
open BinaryFunding (binary q)
open BinaryDelay (horizon supply positive)
open GuardPair (fork left forkSize)
open OuterReserveObstruction (starSize)
open RayShape (tip tipSize)
variable {t b K : Nat} {B : Tree 1} {x y : Trio} {pre tail xs : List Trio}

def Has (b : Nat) (x : Trio) := ∃ i, binary (x i) ∧ (x i).n ≤ b

theorem closed (e : Match x y) (a : Has b y) : Has b x := by
  obtain ⟨i,h,l⟩ := a
  obtain ⟨f,inj,m⟩ := e
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
  exact ⟨j,BinaryFunding.closed (m j) h,(ProfileTrees.mono (m j)).trans l⟩

theorem kit (large : 64 ≤ b) (bin : binary B) (small : B.n ≤ b) :
    ∃ c, MixCode.Kit star B star c (q b) := by
  obtain ⟨c,spec,back⟩ := BinaryDelay.code large bin small
  have bound : b+2 ≤ q b := by
    have h := Nat.pow_le_pow_right (by omega : 0<b+2) (by omega : 1 ≤ 8*b)
    rwa [Nat.pow_one] at h
  have yes : binary tip := by
    apply (BinaryNative.binaryIff _).mpr
    intro e
    have h := ProfileTrees.mono (BinaryNative.whole.mp e)
    rw [tipSize,starSize] at h
    omega
  refine ⟨fun T => fork tip (c T),by rw [starSize]; omega,⟨by rw [starSize]; decide,?_⟩,?_,?_⟩
  · intro V e
    have h := ProfileTrees.mono e
    rw [forkSize] at h
    omega
  · intro T miss
    obtain ⟨lo,hi,no⟩ := spec T miss
    have b : binary (c T) := (BinaryNative.binaryIff _).mpr (fun e => no (BinaryNative.whole.mp e))
    have m : ¬ E star (fork tip (c T)) := fun e =>
      (BinaryNative.binaryIff _).mp (BinaryDelay.forkBinary yes b) (BinaryNative.whole.mpr e)
    refine ⟨?_,?_,fun V e => m (ProfileTrees.law.trans (left _ _) e),m,?_⟩
    · rw [forkSize]; omega
    · rw [forkSize,tipSize]; omega
    intro e
    have h := ProfileTrees.mono e
    rw [forkSize,tipSize,starSize] at h
    omega
  exact fun U V u v h => back _ _ u v (GuardPair.cancel h)

theorem delay (ht : 42 ≤ t) (large : 64 ≤ b) (fund : q b*(K+2) ≤ supply t)
    (opt : Opt t Three (pre++x::tail)) (early : t+pre.length < K) : ¬ Has b x := by
  rintro ⟨i,bin,small⟩
  obtain ⟨c,good⟩ := kit large bin small
  obtain ⟨_,_,order⟩ := MixOrder.orient x i
  obtain ⟨us,ok,len⟩ := (QuadPhase.spec (t-15)).1
  have warm : Play t (us.map (GuardPrefix.wrap star)) :=
    GuardPrefix.pack ok (by rw [starSize]; omega)
  have paid : q b*(K+2) ≤ (us.map (GuardPrefix.wrap star)).length := by
    rw [List.length_map,len]
    exact fund
  apply MixCode.longer good order opt warm
  · intro z m j
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact GuardPair.forkBig _ _
  · intro z m j
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact ⟨good.tag.2 _,fun T h => (good.code T h).2.2.1 _⟩
  · have z := Nat.mul_le_mul_left (q b) (by omega : t+pre.length+1+2 ≤ K+2)
    rw [Nat.mul_add, Nat.mul_comm _ 2] at z
    rw [starSize]
    omega
  have := Nat.le_mul_of_pos_left (K+2) (positive b)
  omega

theorem forced (ht : 42 ≤ t) (large : 64 ≤ b) (start : t ≤ K)
    (fund : q b*(K+2) ≤ supply t) (opt : Opt t Three xs)
    (ok : Three x) (has : Has b x) (fit : cost x ≤ K) : Profile.Present Match xs x := by
  let k := K-t
  have e : Opt t Three (xs.take k ++ xs.drop k) := by rw [List.take_append_drop]; exact opt
  have live : TrioNext.Live Three (xs.take k) x := by
    refine ⟨ok,?_⟩
    intro y m h
    obtain ⟨ls,rs,s⟩ := List.append_of_mem m
    have eq : xs = ls ++ y::(rs ++ xs.drop k) := by
      conv => lhs; rw [←List.take_append_drop k xs,s,List.append_assoc]
      rfl
    have le := congrArg List.length s
    rw [List.length_take,List.length_append,List.length_cons] at le
    exact delay ht large fund (pre:=ls) (tail:=rs++xs.drop k)
      (eq ▸ opt) (by unfold k at le; omega) (closed h has)
  have afford : cost x ≤ t+(xs.take k).length := by
    obtain ⟨ws,p,a,l,_⟩ := BinaryDelay.warm (t:=t) (by omega)
    have n := opt.2.2 _ p a
    have := Nat.le_mul_of_pos_left (K+2) (positive b)
    rw [List.length_take]
    unfold k
    omega
  obtain ⟨y,m,u,v⟩ := e.suffix.maxed.initial TrioNext.law live afford
  exact ⟨y,List.mem_of_mem_drop m,u,v⟩

def SomeBinary (x : Trio) := ∃ i, binary (x i)

theorem eligible (h : SomeBinary x) (low : cost x ≤ b) : Has b x := by
  obtain ⟨i,h⟩ := h
  refine ⟨i,h,?_⟩
  unfold cost at low
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl <;> omega

theorem before (ht : 42 ≤ t) (opt : Opt t Three (pre++x::tail))
    (early : t+pre.length < horizon t) : ¬ SomeBinary x := by
  intro b
  have fit := opt.suffix.1.1
  exact delay ht (BinaryDelay.large ht) (BinaryDelay.pays ht) opt early
    (eligible b (fit.trans early.le))

theorem through (ht : 42 ≤ t) (opt : Opt t Three xs)
    (ok : Three x) (bin : SomeBinary x) (fit : cost x ≤ horizon t) :
    Profile.Present Match xs x :=
  forced ht (BinaryDelay.large ht) (by have := BinaryDelay.reach ht; omega : t ≤ horizon t)
    (BinaryDelay.pays ht) opt ok (eligible bin fit) fit

theorem first (ht : 42 ≤ t) (opt : Opt t Three (x :: xs)) (i : Fin 3) :
    E star (x i) := by
  by_contra h
  have b : binary (x i) := (BinaryNative.binaryIff _).mpr (fun e => h (BinaryNative.whole.mp e))
  exact before ht (pre:=[]) opt (by simp; have := BinaryDelay.reach ht; omega) ⟨i,b⟩

theorem actual (play : Play Trio.initial (x::xs)) (ok : ∀ z ∈ x::xs, Three z)
    (len : (x::xs).length = triple Trio.initial) :
    (∀ i, E star (x i)) ∧
    (∀ y, Three y → SomeBinary y → cost y ≤ Spine.twos 844424930131937 →
      Profile.Present Match (x::xs) y) := by
  have opt := TrioNext.ofMaximum (TrioMore.tripleSpec _) play ok len
  have ht : 42 ≤ Trio.initial := by decide
  refine ⟨first ht opt,?_⟩
  intro y p h low
  have mono {a b : Nat} (e : a ≤ b) : Spine.twos a ≤ Spine.twos b := by
    induction b,e using Nat.le_induction with
    | base => rfl
    | succ b _ ih => rw [Spine.twos]; exact ih.trans Nat.lt_two_pow_self.le
  have bound : 844424930131937 ≤ Trio.initial + BinaryDelay.credit Trio.initial - 30 := by
    have : Trio.initial = 844424930131967 := by decide
    omega
  exact through ht opt p h (low.trans (mono bound))

#print axioms delay
#print axioms forced
#print axioms first
#print axioms actual
end TreeThree.OneArm
end
