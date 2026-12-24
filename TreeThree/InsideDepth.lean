import TreeThree.InsideBridge

noncomputable section
namespace TreeThree.InsideDepth
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open MiddleSingle (Large)
open StrictSeeds (spike form)
open CombLevels (Word tree)
variable {n d : Nat} {T V W U X Y : Tree 1} {x y : Trio}

open InsideWarm (variableRow firstRows firstSpec firstPlay fixedPlay firstAvoid rowMarked markers)
open Inside (m1 Rest)
open TrioNext (Opt)
variable {s r g : Nat} {xs : List Trio}

theorem enough (hn : 5 ≤ n) (lo : 2 ≤ r)
    (mx : Trio.Maximum (Large (n+1)) (3*(n+4)+r) s) :
    3+2^(1000*Trio.initial) ≤ s := by
  obtain ⟨us,p,len,m⟩ := variableRow hn
  have h := DecimalExchange.join (firstPlay hn) (fixedPlay p) (by
    intro x h y q
    obtain ⟨V,a,rfl⟩ := List.mem_map.mp q
    exact firstAvoid hn h (m V a).1)
  have a := mx.2 _ (relax h (by omega)) (List.forall_mem_append.mpr ⟨
    fun _ h => (firstSpec hn h).1, by
      intro y e
      obtain ⟨V,b,rfl⟩ := List.mem_map.mp e
      exact PairStart.ok (by omega) (markers hn).2.2 (m V b).1⟩)
  rw [List.length_append,List.length_map] at a
  exact (Nat.add_le_add_left len 3).trans a

theorem continuation (eq : n+1 = leaves-1)
    (mx : Trio.Maximum (Rest n) (3*(n+4)+3) g) :
    2+2^(1000*Trio.initial) ≤ g := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  obtain ⟨s,h,_⟩ := FivePair.factor eq (le_refl 2)
  obtain ⟨ys,p,v,rfl⟩ := h.1
  have long := enough hn le_rfl h
  have t := TrioNext.ofMaximum h p v rfl
  cases ys with
  | nil => exact (Inside.nonempty eq t rfl).elim
  | cons x ys =>
    have a := Inside.after eq t
    have u := mx.2 _ a.1 a.2.1
    rw [List.length_cons] at long
    omega

def witness (d : Nat) : Nat → Nat
  | 0 => 1+3*d
  | i+1 => 1+d*witness d i

theorem ceiling (hd : 2 ≤ d) (i : Nat) :
    witness d i + 1 ≤ 4*d^(i+1) := by
  induction i with
  | zero => simp [witness]; omega
  | succ i ih =>
    have a := Nat.mul_le_mul_left d ih
    rw [witness,pow_succ,show 4*(d^(i+1)*d) = d*(4*d^(i+1)) by ring]
    rw [Nat.mul_add, Nat.mul_one] at a
    omega

theorem fits {t : Nat} (hd : 2 ≤ d) (h : d ≤ 2^48) (ht : 2 ≤ t) :
    1000*witness d (20*t) ≤ 2^(1000*t) := by
  have l := Nat.pow_le_pow_left h (20*t+1)
  have c := ceiling hd (20*t)
  have a : 1000*witness d (20*t) ≤ 2^12*((2^48)^(20*t+1)) := by
    rw [show (2:Nat)^12 = 4096 by decide]
    omega
  refine a.trans ?_
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem funds (eq : n+1 = leaves-1)
    (mx : Trio.Maximum (Rest n) (3*(n+4)+3) g) :
    1000*witness (n+2) (20*Trio.initial) ≤ n+4+3+g := by
  have l := continuation eq mx
  have a := fits (d:=n+2) (t:=Trio.initial) (by omega)
    (by unfold leaves at eq; norm_num; omega) (by decide)
  omega

def size (d j q : Nat) : Nat → Nat
  | 0 => 1+d+j+q
  | i+1 => 1+(d+j-2*q)+q*size d j q i

theorem bounded (hd : 2 ≤ d) {j q : Nat} (hj : j ≤ d) (hq : q ≤ j) (i : Nat) :
    size d j q i ≤ witness d i := by
  have tall (k) : 2 ≤ witness d k := by
    induction k with
    | zero => rw [witness]; omega
    | succ k ih =>
      have := Nat.mul_le_mul hd ih
      rw [witness]; omega
  induction i with
  | zero => rw [witness,size]; omega
  | succ i ih =>
    have a := Nat.mul_le_mul_left q ih
    have b := Nat.mul_le_mul_left (d-q) (tall i)
    have e : d*witness d i = (d-q)*witness d i + q*witness d i := by
      rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    rw [witness,size]
    omega

theorem allFunds (eq : n+1 = leaves-1) {j q : Nat} (hj : j ≤ n+2) (hq : q ≤ j)
    (mx : Trio.Maximum (Rest n) (3*(n+4)+3) g) :
    1000*size (n+2) j q (20*Trio.initial) ≤ n+4+3+g :=
  (Nat.mul_le_mul_left _ (bounded (by omega) hj hq _)).trans (funds eq mx)

#print axioms enough
#print axioms continuation
#print axioms ceiling
#print axioms fits
#print axioms funds
#print axioms bounded
#print axioms allFunds
end TreeThree.InsideDepth
end
