import TreeThree.MixedReplay
import TreeThree.MixedWarm
import TreeThree.StarDelay

/-! An initial segment avoids both mixed triples, in either order. -/
noncomputable section
namespace TreeThree.MixedDelay
open TreeResearch
open ProfileTrees (E)
open RayShape (bush bushSize up)
open FullCode (full)
open GuardPair (fork forkSize forkBig)
open ArmReplay (stem stemSize stemIn stemCancel)
open StarWarm (leaves)
open StarSpare (High)
open StarTypes (One Two Large low pad)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open MixOrder (Both)
variable {M N T U V W L T' U' V' W' : Tree 1} {x y p q : Trio}
  {j k : Nat} {c : Tree 1 → Tree 1}

local notation "A" => (bush leaves)
local notation "B" => (bush (leaves+1))
local notation "D" => (full leaves 2)
local notation "R" => (full leaves 6)

open GlobalExchange
open TrioNext (Opt)
variable {pre xs : List Trio}

def Arrangement (M N : Tree 1) :=
  (M = up A ∧ N = StarForms.Elong leaves) ∨ (M = StarForms.Elong leaves ∧ N = up A)

set_option exponentiation.threshold 1000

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

theorem early (cases : Arrangement M N)
    (opt : Opt Trio.initial Three (pre++x::xs))
    (k : pre.length < StarDelay.cut Trio.initial) : ¬ Match x ![M,M,N] := by
  intro h
  obtain ⟨ws,start,allowed,len,stay⟩ := MixedWarm.actual cases
  obtain ⟨many,long⟩ := room (by decide : 601 ≤ Trio.initial) k len
  obtain ⟨c,kit⟩ := make
  have avoid : ∀ y ∈ xs, ¬ Match StarChoice.candidate y := by
    intro y m e
    cases pre with
    | nil => exact opt.1.2.1 y m (TrioNext.law.trans (StarOpening.first opt).1 e)
    | cons z zs =>
      exact opt.1.2.1 y (List.mem_append_right _ (List.mem_cons_of_mem _ m))
        (TrioNext.law.trans (StarOpening.first opt).1 e)
  have has : ∀ y ∈ xs, MixedCases.Kind M y := by
    intro y m
    exact MixedCases.choose cases (avoid y m)
      (fun e => opt.suffix.1.2.1 y m (TrioNext.law.trans h e))
  obtain ⟨ys,ok,size,seen⟩ := replay rfl kit (MixedCases.fit cases).1 opt.suffix.1.2.2 has many
  have join : Play Trio.initial (ws++ys) := by
    apply DecimalExchange.join start ok
    intro y m u l e
    obtain ⟨z,_,p,r,j,rfl⟩ := seen u l
    exact r.avoid kit j ((show Want M y from stay y m).map e)
  have permit : ∀ y ∈ ys, Three y := by
    intro y m
    obtain ⟨z,l,p,r,j,rfl⟩ := seen y m
    exact StarTypes.padThree (r.eligible kit (opt.suffix.2.1 _ (List.mem_cons_of_mem _ l)).1) j
  have cap := opt.2.2 _ join (List.forall_mem_append.mpr ⟨allowed,permit⟩)
  rw [List.length_append,List.length_append,List.length_cons,size] at cap
  have := Nat.le_mul_of_pos_left xs.length positive
  omega

/-- Both mixed shapes must occur beyond the cut. -/
theorem forced (cases : Arrangement M N) (opt : Opt Trio.initial Three xs) :
    Profile.Present Match (xs.drop (StarDelay.cut Trio.initial)) ![M,M,N] := by
  let k := StarDelay.cut Trio.initial
  obtain ⟨_,_,m⟩ := MixedCases.fit cases
  have swap : Arrangement N M := Or.symm cases |>.imp And.symm And.symm
  have n := (MixedCases.fit swap).2.2
  rw [bushSize] at m n
  have live : TrioNext.Live Three (xs.take k) ![M,M,N] := by
    constructor
    · have l : 3 ≤ leaves := by decide
      intro j
      rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
      · change 3 ≤ M.n
        omega
      · change 3 ≤ M.n
        omega
      change 3 ≤ N.n
      omega
    intro y mem h
    obtain ⟨ls,rs,e⟩ := List.append_of_mem mem
    have eq : xs = ls ++ y::(rs ++ xs.drop k) := by
      conv => lhs; rw [←List.take_append_drop k xs,e,List.append_assoc]
      rfl
    have a := congrArg List.length e
    rw [List.length_take,List.length_append,List.length_cons] at a
    exact early (pre:=ls) (xs:=rs ++ xs.drop k) cases (eq ▸ opt)
      (show ls.length < k by omega) h
  obtain ⟨ws,warm,all,len,_⟩ := StarWarm.actual
  have r := StarDelay.room (by decide : 4 ≤ Trio.initial) (len.trans (opt.2.2 ws warm all))
  have affordable : cost ![M,M,N] ≤ Trio.initial+(xs.take k).length := by
    change M.n+M.n+N.n ≤ _
    rw [m,n,List.length_take]
    have e : leaves+1+1+(leaves+1+1)+(leaves+1+1) = Trio.initial+1 := by decide
    unfold k
    omega
  have e : Opt Trio.initial Three (xs.take k ++ xs.drop k) := by
    rw [List.take_append_drop]
    exact opt
  exact e.suffix.maxed.initial TrioNext.law live affordable

#print axioms room
#print axioms early
#print axioms forced
end TreeThree.MixedDelay
end
