import TreeThree.Chart
import TreeThree.Alternatives
import TreeThree.Cuts

/-!
The first m-fork cut in an optimum is late. A larger survivor following
that cut would pay for a longer history starting with only higher layers.
Consequently all higher terms after the cut were already affordable there.
This argument includes the upper boundary with one spare unary step. The
odd starting turn with no spare step is a separate case.
-/

namespace TreeThree.Exchange
open TreeResearch CombLevels StandardTree GlobalExchange
open CombChart (view Q)
open Clocks (iter)

theorem postpone {u m : Nat}
    (bound : ∀ {m D k l t : Nat} {xs : List Classes.Cell},
      2 ≤ m → 1 ≤ D → 1 ≤ t → k ≤ D → l ≤ D →
      Classes.play t xs → Classes.fitsRoom m k l xs →
      t + xs.length + 1 ≤ iter m (k+1) (16*m*D*(t+1)))
    (big : 4096 ≤ u) (hm : 3 ≤ m) (fit : 2*m+4 ≤ u) : Fixed.CanPostpone u m := by
  intro pre cut xs legal allow maximal before atCut
  let j := u + pre.length
  have start : u ≤ j := Nat.le_add_right _ _
  have small : m ≤ u := by omega
  have two : 2 ≤ m := by omega
  have at_end : u + peak u (Fixed.atLeast m) = j + 1 + xs.length := by
    rw [←maximal, List.length_append, List.length_cons]
    unfold j
    omega
  obtain ⟨prefix_ok, suffix_ok, cross⟩ := splitLegal legal
  have suffix : TreeLegal j (cut::xs) := suffix_ok
  have above : ∀ T ∈ pre, Fixed.atLeast (m+1) T := by
    intro T hT
    rw [←Fixed.outsideEq]
    exact ⟨allow T (List.mem_append_left _ hT),before T hT⟩
  have low : Fixed.layer m cut := by
    rw [←Fixed.insideEq]
    exact ⟨allow cut (List.mem_append_right _ (by simp)),atCut⟩
  have all : Permit (Fixed.atLeast m) xs :=
    fun T hT => allow T (List.mem_append_right _ (List.mem_cons_of_mem _ hT))
  have live : ∀ T ∈ xs, FinalReserve.Alive pre T :=
    fun T hT Y hY => cross Y hY T (List.mem_cons_of_mem _ hT)
  have width : ∀ T ∈ xs, forks (view T) < u := by
    have cap := CombUpper.forkCap (by omega : 9 ≤ u) legal (by
      intro T hT
      obtain ⟨w,rep,ge⟩ := allow T hT
      exact ⟨w,rep,hm.trans ge⟩)
    intro T hT
    have := cap T (List.mem_append_right _ (List.mem_cons_of_mem _ hT))
    omega
  have q := CombBudget.baseQ (u:=u) (j:=j) (by omega)
  have upper {n k l : Nat} {ys : List Classes.Cell}
      (good : Classes.play (j+1) ys) (room : Classes.fitsRoom m k l ys)
      (len : ys.length = xs.length) (tags : k ≤ 2*Q u j) (slots : l ≤ 2*Q u j)
      (scaled : 16*m*(2*Q u j)*(j+2) ≤ iter m n 4) :
      u + peak u (Fixed.atLeast m) + 1 ≤ iter m (n+(k+1)) 4 := by
    rw [at_end, ←len, Clocks.iter_add]
    exact Nat.le_trans (bound two (by omega) (by omega) tags slots good room)
      (Clocks.iter_mono m (k+1) scaled)
  have late : 2^(u*u) < j := by
    apply Nat.lt_of_not_ge
    intro early
    obtain ⟨ys,good,room,len⟩ := Chart.early hm suffix low all width
    have cap := upper good room len (by omega) (by omega)
      (Clocks.earlySetup big start two small)
    rw [show Q u j + (Q u j+1) = 2*Q u j+1 by omega] at cap
    have better := Nat.lt_of_lt_of_le (Clocks.earlyFinish big early hm fit)
      (Alternatives.doubleLayer u m)
    exact (Nat.not_le_of_lt better) (Nat.le_trans (Nat.le_succ _) cap)
  intro T hT outside
  change T.n ≤ j
  apply Nat.le_of_not_gt
  intro huge
  obtain ⟨ids,nd,qty,pick,ys,good,room,len⟩ := Chart.late hm suffix low all width live
  have cap := upper good room len (by omega) (by omega) (Clocks.lateSetup big late two small)
  rw [show j/4 + (j+ids.length+1) = j/4+j+ids.length+1 by omega] at cap
  have fund := Funding.fund big late ids nd pick
  have high : Fixed.atLeast (m+1) T := by
    rw [←Fixed.outsideEq]
    exact ⟨all T hT,outside⟩
  obtain ⟨w,rep,ge⟩ := high
  have actual := CombChart.viewRep (T:=T) ⟨w,rep⟩
  have aboveT := ge.trans (forkMono (FinalLines.comp rep.2.2 actual.2.1))
  have size := Funding.sizeFund (width T hT) aboveT
    (FinalReserve.smallerAlive (live T hT) actual.2.2) (huge.trans_eq actual.1)
  have better := Nat.lt_of_lt_of_le
    (Clocks.lateFinish big late hm small fund (by omega))
    (Alternatives.continueAt prefix_ok above)
  exact (Nat.not_le_of_lt better) (Nat.le_trans (Nat.le_succ _) cap)

#print axioms postpone
end TreeThree.Exchange
