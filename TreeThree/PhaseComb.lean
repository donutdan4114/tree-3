import TreeThree.PhaseCuts

/-! A complete characterization of longest comb histories by consecutive
optimal exact-count layers. The order *within* each such layer is left free. -/
namespace TreeThree.Phase
open TreeResearch StandardTree GlobalExchange
open CombLevels
open Fixed (layer atLeast)
open Layers (run top step)

variable {t low count : Nat} {xs : List (Tree 1)}

/-- Exact fork counts low+count−1 down through low, in this order. Every
block is nonempty, is best at its own clock, and spends its first budget.
This mirrors the recursion for the arithmetic endpoint Layers.run. -/
def Schedule (t low : Nat) : Nat → List (Tree 1) → Prop
  | 0, xs => xs = []
  | n+1, xs => ∃ pre last, xs = pre ++ last ∧ Schedule t (low+1) n pre ∧
      Block (run (low+1) n t) (layer low) last

theorem Schedule.clock (h : Schedule t low count xs) : t + xs.length = run low count t := by
  induction count generalizing low xs with
  | zero => rw [show xs=[] from h]; rfl
  | succ n ih =>
    obtain ⟨pre,last,rfl,hp,hl⟩ := h
    rw [List.length_append,←Nat.add_assoc,ih hp,hl.1.2.2,Comb.layer]
    rfl

theorem Schedule.valid (h : Schedule t low count xs) :
    TreeLegal t xs ∧ Permit (atLeast low) xs := by
  induction count generalizing low xs with
  | zero => rw [show xs=[] from h]; exact ⟨trivial,by simp [Permit]⟩
  | succ n ih =>
    obtain ⟨pre,last,rfl,hp,hl⟩ := h
    obtain ⟨ok,allowed⟩ := ih hp
    obtain ⟨legal,exactly,_⟩ := hl.1
    rw [←hp.clock] at legal
    refine ⟨DecimalExchange.join ok legal ?_,?_⟩
    · intro x a y b cmp
      obtain ⟨s,rx,hx⟩ := allowed x a
      obtain ⟨w,ry,hy⟩ := exactly y b
      have := forkMono (FinalLines.comp rx.2.2 (FinalLines.comp cmp ry.2.1))
      omega
    intro x m
    rcases List.mem_append.mp m with a|a
    · obtain ⟨s,r,f⟩ := allowed x a
      exact ⟨s,r,by omega⟩
    obtain ⟨s,r,f⟩ := exactly x a
    exact ⟨s,r,f.ge⟩

theorem layerBlock (opt : Best t (layer low) xs) (room : 2*low+1 ≤ t) :
    Block t (layer low) xs := by
  let w : Word := ⟨0,List.replicate low 0⟩
  have zero : (List.replicate low (0:Nat)).sum = 0 := by
    induction low with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  refine block (layerExtends low) opt (x:=tree w) ⟨w,canonical w,?_⟩ ?_
  · simp [w,forks]
  rw [cost]
  simpa [weight,w,forks,zero,Nat.add_comm] using room

private theorem snoc {ys : List (Tree 1)} (h : Schedule t (low+1) count xs)
    (opt : Best (t+xs.length) (layer low) ys) (room : 2*low+1 ≤ t) :
    Schedule t low (count+1) (xs++ys) := by
  rw [h.clock] at opt
  exact ⟨xs,ys,rfl,h,layerBlock opt (by rw [←h.clock]; omega)⟩

theorem descending (big : 4096 ≤ t) (lo : 3 ≤ low) (hi : low + count = top t)
    (opt : Best t (atLeast low) xs) : Schedule t low (count+1) xs := by
  induction count generalizing low xs with
  | zero =>
    rw [Nat.add_zero] at hi
    subst low
    have exactLayer : Best t (layer (top t)) xs := ⟨opt.1,Fixed.topCollapse opt.1 opt.2.1,
      opt.2.2.trans (Fixed.topPeak _)⟩
    exact ⟨[],xs,rfl,rfl,layerBlock exactLayer (by unfold top; rw [run]; omega)⟩
  | succ n ih =>
    obtain ⟨a,b,rfl,h,k⟩ := cut (Fixed.ideal low) (Optimum.postpone big lo (by omega))
      (Fixed.outsideEq low) (Fixed.insideEq low) (layerExtends low) opt
    have front := ih (by omega) (by omega) h
    exact snoc front (by rw [h.2.2]; exact k) (by unfold top at hi; omega)

/-- Every longest comb suffix follows the exact descending schedule. -/
theorem comb (big : 4096 ≤ t) (opt : Best t Full xs) :
    Schedule t 0 (top t + 1) xs := by
  have topLarge : 3 ≤ top t := by unfold top; omega
  obtain ⟨a,rest,rfl,ha,hr⟩ := threeCut big opt
  obtain ⟨b,rest,rfl,hb,hr⟩ := twoCut (by omega) hr
  obtain ⟨c,d,rfl,hc,hd⟩ := pathCut hr
  have high := descending (count:=top t - 3) big (by decide : 3 ≤ 3) (by omega) ha
  have two := snoc (low:=2) high hb (by omega)
  have one := snoc (low:=1) two (ys:=c)
    (by rw [List.length_append,←Nat.add_assoc]; exact hc) (by omega)
  have all := snoc (low:=0) one (ys:=d)
    (by rw [List.length_append,List.length_append,←Nat.add_assoc,←Nat.add_assoc]; exact hd)
    (by omega)
  rw [show top t - 3 + 1 + 1 + 1 + 1 = top t + 1 by omega] at all
  simpa only [List.append_assoc] using all

/-- One may also independently choose any optimal block at each prescribed
clock. The resulting combined history is always optimal. -/
theorem combIff (big : 4096 ≤ t) :
    Best t Full xs ↔ Schedule t 0 (top t + 1) xs := by
  refine ⟨comb big,fun h => ?_⟩
  obtain ⟨ys,ok,mem,len⟩ := (peakSpec t Full).1
  have endpoint := (comb big (xs:=ys) ⟨ok,mem,len⟩).clock
  obtain ⟨legal,allowed⟩ := h.valid
  refine ⟨legal,?_,by have := h.clock; omega⟩
  intro y m
  obtain ⟨w,r,_⟩ := allowed y m
  exact ⟨w,r⟩

/-- The start of each layer is an explicit arithmetic function of the
initial comb turn and its fork count, the same for every best play. -/
def start (t m : Nat) := run (m+1) (top t - m) t

private theorem locate {m : Nat} (h : Schedule t low count xs)
    (lo : low ≤ m) (hi : m < low + count) :
    ∃ a b c, xs = a ++ b ++ c ∧ t + a.length = run (m+1) (low+count-(m+1)) t ∧
      Block (t+a.length) (layer m) b ∧ t+a.length+b.length = step m (t+a.length) := by
  induction count generalizing low xs with
  | zero => omega
  | succ n ih =>
    obtain ⟨pre,last,rfl,hp,hl⟩ := h
    by_cases e : low = m
    · subst low
      refine ⟨pre,last,[],by simp,?_,by rw [hp.clock]; exact hl,?_⟩
      · rw [hp.clock,show m+(n+1)-(m+1) = n by omega]
      rw [hp.clock,hl.1.2.2,Comb.layer]
    obtain ⟨a,b,c,rfl,eq,r⟩ := ih hp (by omega) (by omega)
    exact ⟨a,b,c++last,by simp [List.append_assoc],by
      rw [show low+(n+1) = low+1+n by omega]; exact eq,r⟩

theorem layerAt {m : Nat} (big : 4096 ≤ t) (opt : Best t Full xs) (le : m ≤ top t) :
    ∃ a b c, xs = a ++ b ++ c ∧ t + a.length = start t m ∧
      Block (start t m) (layer m) b ∧ start t m + b.length = step m (start t m) := by
  obtain ⟨a,b,c,e,h,k⟩ := locate (comb big opt) (Nat.zero_le m) (by omega)
  rw [show 0 + (top t + 1) - (m+1) = top t - m by omega] at h
  rw [h] at k
  exact ⟨a,b,c,e,h,k⟩

#print axioms combIff
#print axioms layerAt
end TreeThree.Phase
