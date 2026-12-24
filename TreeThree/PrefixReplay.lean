import TreeThree.MixedRank
import TreeThree.StarDelay

/-! A reusable exchange for the uncapped Three game. The code may
depend on the proposed blocker but must handle every later triple
missing the two forbidden patterns, including all permutations. -/
noncomputable section
namespace TreeThree.MixedDelay
set_option exponentiation.threshold 1000

theorem positive : 0 < copies := Nat.pow_pos (by decide : 0 < 2)

theorem room {t i n : Nat} (big : 601 ≤ t) (small : i < StarDelay.cut t)
    (len : 2^(1000*t) ≤ n) : copies*(t+i+1)+2*copies ≤ t+n ∧ i+1 < n := by
  have l : 999*t < StarDelay.cut t := Nat.lt_two_pow_self
  have h := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 600+(1+999*t) ≤ 1000*t by omega)
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_one] at h
  have r : copies*(2*StarDelay.cut t) ≤ n := h.trans len
  constructor
  · rw [Nat.mul_comm 2 copies,←Nat.mul_add]
    exact (Nat.mul_le_mul_left copies (show t+i+1+2 ≤ 2*StarDelay.cut t by omega)).trans
      (r.trans (Nat.le_add_left n t))
  have := (Nat.le_mul_of_pos_left _ positive).trans r
  omega

end TreeThree.MixedDelay

namespace TreeThree.PrefixReplay
open TreeResearch GlobalExchange
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open TrioNext (Opt)
open StarTypes (play length member pad)
open MixedDelay (copies positive)
variable {P : Trio → Prop} {I : Trio → Trio → Prop} {x y p q u : Trio}
variable {b s t : Nat} {pre xs ws : List Trio}

structure Code (u : Trio) (P : Trio → Prop) (I : Trio → Trio → Prop) : Prop where
  choose : ∀ x, ¬ Match StarChoice.candidate x → ¬ Match u x → ∃ p, I x p
  price : ∀ {x p}, I x p → cost p ≤ copies*cost x+copies
  legal : ∀ {x p}, I x p → Three x → Three p
  separate : ∀ {x p y}, I x p → P y → ∀ j, ¬ Match y (pad p j)
  reflect : ∀ {x p y q j k}, I x p → I y q → Match (pad p j) (pad q k) → Match x y

def Warm (P : Trio → Prop) := ∃ ws, Play Trio.initial ws ∧ (∀ x ∈ ws, Three x) ∧
  2^(1000*Trio.initial) ≤ ws.length ∧ ∀ x ∈ ws, P x

def Delayed (u : Trio) := ∀ ⦃pre x xs⦄, Opt Trio.initial Three (pre++x::xs) →
  pre.length < StarDelay.cut Trio.initial → ¬ Match x u

set_option exponentiation.threshold 1000

theorem replay (price : ∀ {x p}, I x p → cost p ≤ copies*cost x+copies)
    (back : ∀ {x p y q j k}, I x p → I y q → Match (pad p j) (pad q k) → Match x y)
    (eq : copies = b) (ok : Play s xs)
    (has : ∀ x ∈ xs, ∃ p, I x p) (room : b*s+2*b ≤ t) :
    ∃ ys, Play t ys ∧ ys.length = b*xs.length ∧
      ∀ y ∈ ys, ∃ z ∈ xs, ∃ p, I z p ∧ ∃ j, y = pad p j := by
  induction xs generalizing s t with
  | nil => exact ⟨[],trivial,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨p,h⟩ := has x List.mem_cons_self
    have bd := price h
    rw [eq] at bd
    have small := bd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left b ok.1) b)
    have first := play small room le_rfl
    obtain ⟨ys,after,len,seen⟩ := ih (t:=t+(StarTypes.copies p b).length) ok.2.2
      (fun v m => has v (List.mem_cons_of_mem _ m)) (by rw [length,Nat.mul_succ]; omega)
    refine ⟨_,DecimalExchange.join first after ?_,?_,?_⟩
    · intro v m w n e
      obtain ⟨j,_,rfl⟩ := member m
      obtain ⟨y,l,q,r,k,rfl⟩ := seen w n
      exact ok.2.1 y l (back h r e)
    · rw [List.length_append,length,len,List.length_cons,Nat.mul_succ,Nat.add_comm]
    intro y m
    rcases List.mem_append.mp m with l|r
    · obtain ⟨j,_,e⟩ := member l
      exact ⟨x,List.mem_cons_self,p,h,j,e⟩
    obtain ⟨v,n,w⟩ := seen _ r
    exact ⟨v,List.mem_cons_of_mem _ n,w⟩

theorem Code.early (a : Code u P I) (warm : Warm P) : Delayed u := by
  intro pre x xs opt k h
  obtain ⟨ws,start,allowed,len,stay⟩ := warm
  obtain ⟨many,long⟩ := MixedDelay.room (by decide : 601 ≤ Trio.initial) k len
  have avoid : ∀ y ∈ xs, ¬ Match StarChoice.candidate y := by
    intro y m e
    cases pre with
    | nil => exact opt.1.2.1 y m (TrioNext.law.trans (StarOpening.first opt).1 e)
    | cons z zs =>
      exact opt.1.2.1 y (List.mem_append_right _ (List.mem_cons_of_mem _ m))
        (TrioNext.law.trans (StarOpening.first opt).1 e)
  have has : ∀ y ∈ xs, ∃ p, I y p := by
    intro y m
    exact a.choose y (avoid y m)
      (fun e => opt.suffix.1.2.1 y m (TrioNext.law.trans h e))
  obtain ⟨ys,ok,size,seen⟩ := replay a.price a.reflect rfl opt.suffix.1.2.2 has many
  have join : Play Trio.initial (ws++ys) := by
    apply DecimalExchange.join start ok
    intro y m u l e
    obtain ⟨z,_,p,r,j,rfl⟩ := seen u l
    exact a.separate r (stay y m) j e
  have permit : ∀ y ∈ ys, Three y := by
    intro y m
    obtain ⟨z,l,p,r,j,rfl⟩ := seen y m
    exact StarTypes.padThree (a.legal r (opt.suffix.2.1 _ (List.mem_cons_of_mem _ l)).1) j
  have cap := opt.2.2 _ join (List.forall_mem_append.mpr ⟨allowed,permit⟩)
  rw [List.length_append,List.length_append,List.length_cons,size] at cap
  have := Nat.le_mul_of_pos_left xs.length positive
  omega

theorem Delayed.forced (delay : Delayed u) (opt : Opt Trio.initial Three xs)
    (size : cost u ≤ Trio.initial+StarDelay.cut Trio.initial)
    (ok : Three x) (into : Match x u) :
    Profile.Present Match (xs.drop (StarDelay.cut Trio.initial)) x := by
  let k := StarDelay.cut Trio.initial
  have live : TrioNext.Live Three (xs.take k) x := by
    refine ⟨ok,?_⟩
    intro y mem h
    obtain ⟨ls,rs,e⟩ := List.append_of_mem mem
    have eq : xs = ls ++ y::(rs ++ xs.drop k) := by
      conv => lhs; rw [←List.take_append_drop k xs,e,List.append_assoc]
      rfl
    have a := congrArg List.length e
    rw [List.length_take,List.length_append,List.length_cons] at a
    exact delay (pre:=ls) (xs:=rs ++ xs.drop k) (eq ▸ opt)
      (show ls.length < k by omega) (TrioNext.law.trans h into)
  obtain ⟨ws,warm,all,len,_⟩ := StarWarm.actual
  have r := StarDelay.room (by decide : 4 ≤ Trio.initial) (len.trans (opt.2.2 ws warm all))
  have affordable : cost x ≤ Trio.initial+(xs.take k).length := by
    have := (TrioNext.mono into).trans size
    rw [List.length_take]
    unfold k
    omega
  have e : Opt Trio.initial Three (xs.take k ++ xs.drop k) := by
    rw [List.take_append_drop]
    exact opt
  exact e.suffix.maxed.initial TrioNext.law live affordable

theorem Delayed.second (delay : Delayed u) (opt : Opt Trio.initial Three (y::x::xs)) :
    ¬ Match x u :=
  delay (pre:=[y]) opt ((by decide : 1 < Trio.initial).trans
    (StarDelay.room (by decide : 4 ≤ Trio.initial) le_rfl).1)

#print axioms replay
#print axioms Code.early
#print axioms Delayed.forced
#print axioms Delayed.second
end TreeThree.PrefixReplay
end
