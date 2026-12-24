import TreeThree.StarHighKit

/-! Pay for the complete markers with the binary comb play. Work
symbolically until the arity and starting cost are substituted. -/
noncomputable section
namespace TreeThree.StarHigh
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize)
open FullCode (full fullSize fullDegree)
open QuadPhase (Trio Play)
open TrioMore (Three)
open TrioNext (Opt)
open StarWarm (leaves)
variable {d i k n t p q : Nat} {x : Trio} {pre xs : List Trio}

theorem fullBound (hd : d+1 ≤ 2^48) (i : Nat) :
    (full d i).n ≤ 2^(48*i) := by
  induction i with
  | zero => simp [full]
  | succ i ih =>
    rw [fullSize,Nat.mul_succ,Nat.add_comm (48*i),Nat.pow_add]
    have le := Nat.mul_le_mul hd ih
    rw [Nat.succ_mul] at le
    have := (full d i).nonempty
    omega

theorem feeBound (hd : d+1 ≤ 2^48) (ht : 1 ≤ t) :
    fee d (2*t) ≤ 2^(300*t) := by
  have le := Nat.mul_le_mul (by omega : d ≤ 2^48) (fullBound hd (2*(2*t)))
  rw [←Nat.pow_add] at le
  have a := le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 48+48*(2*(2*t)) ≤ 299*t by omega))
  have b := Nat.lt_two_pow_self (n:=299*t)
  have c := Nat.pow_le_pow_right (by decide : 0 < 2) (show 299*t+1 ≤ 300*t by omega)
  rw [Nat.pow_succ] at c
  unfold fee
  omega

theorem pay (hd : d+1 ≤ 2^48) (ht : d+1 ≤ t) (hp : p < t) (hq : 2^(1000*t) ≤ q) :
    fee d (2*t)*(t+p+1)+2*fee d (2*t)+2*(bush (d+1)).n+9 ≤ t+q ∧ p+1 < q := by
  have times : t+p+1+2 ≤ 2^(5*t) := by
    have := Nat.lt_two_pow_self (n:=5*t)
    omega
  have a := Nat.mul_le_mul (feeBound hd (by omega : 1 ≤ t)) times
  rw [←Nat.pow_add,Nat.mul_add,Nat.mul_comm _ 2] at a
  have b := Nat.lt_two_pow_self (n:=300*t+5*t)
  have c := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 300*t+5*t+1 ≤ 1000*t by omega)
  rw [Nat.pow_succ] at c
  rw [bushSize]
  omega

theorem highAt {ws : List Trio}
    (hd : 3 ≤ d) (small : d+1 ≤ 2^48) (ht : d+1 ≤ t)
    (opt : Opt t Three (pre++x::xs)) (early : pre.length < t)
    (ok : Play t ws) (all : ∀ z ∈ ws, Three z) (large : 2^(1000*t) ≤ ws.length)
    (high : ∀ z ∈ ws, ∀ j, E (bush (d+1)) (z j)) (j : Fin 3) :
    E (bush (d+1)) (x j) := by
  by_contra no
  obtain ⟨I,J,order⟩ := MixOrder.orient x j
  have size : (x j).n ≤ 2*t := by
    have := opt.suffix.1.1
    have := order.price
    omega
  have fits := FullSize.fit no size
  obtain ⟨c,kit,low⟩ := make hd (by omega : 1 ≤ 2*t) fits
  obtain ⟨room,beats⟩ := pay small ht early large
  apply MixCode.longer kit order opt ok all _ room beats
  intro z m a
  exact ⟨fun e => fullDegree _ _ (ProfileTrees.law.trans (high z m a) e),
    fun T ban e => low T ban (ProfileTrees.law.trans (high z m a) e)⟩

/-- Every arm has the full smaller star in each of the first t moves. -/
theorem high (opt : Opt Trio.initial Three (pre++x::xs)) (early : pre.length < Trio.initial)
    (j : Fin 3) : E (bush leaves) (x j) := by
  obtain ⟨ws,ok,all,large,good⟩ := StarWarm.actual
  exact highAt (d:=leaves-1) (by decide) (by decide) (by decide) opt early ok all large
    (fun z m => (good z m).1) j

theorem first (opt : Opt Trio.initial Three (x::xs)) (j : Fin 3) :
    E (bush leaves) (x j) := high (pre:=[]) opt (by decide) j

theorem before (opt : Opt Trio.initial Three xs) (m : x ∈ xs.take Trio.initial) :
    ∀ j, E (bush leaves) (x j) := by
  obtain ⟨ls,rs,h⟩ := List.append_of_mem m
  have e : xs = ls ++ x::(rs ++ xs.drop Trio.initial) := by
    conv => lhs; rw [←List.take_append_drop Trio.initial xs,h,List.append_assoc]
    rfl
  have a := congrArg List.length h
  rw [List.length_take,List.length_append,List.length_cons] at a
  exact high (pre:=ls) (xs:=rs ++ xs.drop Trio.initial) (e ▸ opt) (by omega)

/-- Inserting at the cut after t steps forces every eligible triple
with a low arm through allowance 2t. -/
theorem forced (opt : Opt Trio.initial Three xs) (p : Three x)
    (low : ∃ j, ¬ E (bush leaves) (x j)) (size : QuadPhase.cost x ≤ 2*Trio.initial) :
    Profile.Present QuadPhase.Match xs x := by
  have live : TrioNext.Live Three (xs.take Trio.initial) x := by
    refine ⟨p,?_⟩
    rintro y m ⟨f,inj,sub⟩
    obtain ⟨j,ban⟩ := low
    obtain ⟨i,rfl⟩ := Finite.surjective_of_injective inj j
    exact ban (ProfileTrees.law.trans (before opt m i) (sub i))
  have fit : QuadPhase.cost x ≤ Trio.initial+(xs.take Trio.initial).length := by
    have ht : 42 ≤ Trio.initial := by decide
    have := BinaryDelay.reach ht
    have := BinaryDelay.length ht opt
    rw [List.length_take]
    omega
  have e : Opt Trio.initial Three (xs.take Trio.initial ++ xs.drop Trio.initial) := by
    rw [List.take_append_drop]
    exact opt
  obtain ⟨y,m,u,v⟩ := e.suffix.maxed.initial TrioNext.law live fit
  exact ⟨y,List.mem_of_mem_drop m,u,v⟩

#print axioms forced
#print axioms pay
#print axioms highAt
#print axioms high
#print axioms first
end TreeThree.StarHigh
end
