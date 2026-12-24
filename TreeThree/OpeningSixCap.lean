import TreeThree.OpeningSix
import TreeThree.SecondCap

/-! Exact optimum when the budget stops increasing after one move.
No conclusion about which triples begin an uncapped optimum is assumed. -/
noncomputable section
namespace TreeThree.OpeningSix
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
open TrioMore (Pair Three pair triple)
open Profile (Ready Present Maxed)
open TagPeak (Lift)
open scoped Classical
variable {x y z w : Trio} {xs ys : List Trio} {t s b : Nat} {P : Trio → Prop}
variable {i j k : Fin 3} {A B : Tree 1}
open SecondLift (Ext)
open RayShape (bush tip node up chain)
open Second (Top putCancel)
variable {T : Tree 1} {n : Nat}
open SecondCap (tally best card uniqueShapes noExtension)

def ceiling (t : Nat) (x : Trio) := Three x ∧ cost x ≤ t+1

theorem rule : Rule Three 9 := .inr ⟨rfl,rfl⟩

theorem joined (px : Three x) (sz : cost x = t)
    (a : Opt (t+1) (Live (ceiling t) [x]) xs) :
    Play t (x::xs) ∧ ∀ z ∈ x::xs, ceiling t z := by
  refine ⟨⟨sz.le,fun z m => (a.2.1 z m).2 x (by simp),a.1⟩,?_⟩
  intro z m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨px,by omega⟩
  exact (a.2.1 _ m).1

theorem count {F : Finset (Set Trio)} (px : Three x) (sz : cost x = t) (f : Front x F)
    (a : Opt (t+1) (Live (ceiling t) [x]) xs) :
    (x::xs).length + F.card = tally (ceiling t) := by
  let C := ((x::xs).map shape).toFinset
  have sep : Disjoint C F := by
    apply Finset.disjoint_left.mpr
    intro w m g
    obtain ⟨z,⟨_,e,u⟩,rfl⟩ := (f w).mp g
    obtain ⟨v,l,q⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    rcases List.mem_cons.mp l with rfl|l
    · have := TagExact.sameCost q
      omega
    exact (a.2.1 v l).2 x (by simp) (law.trans e (shapeEq.mp q).2)
  have full : Catalog (ceiling t) (C ∪ F) := by
    intro w
    rw [Finset.mem_union,f w]
    constructor
    · rintro (m|⟨z,⟨p,_,c⟩,rfl⟩)
      · obtain ⟨z,l,q⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
        exact ⟨z,(joined px sz a).2 z l,q⟩
      exact ⟨z,⟨p,by omega⟩,rfl⟩
    rintro ⟨z,h,rfl⟩
    have le := h.2
    by_cases e : Match x z
    · have u := TrioNext.mono e
      rcases u.eq_or_lt with q|q
      · exact Or.inl (List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨x,.head _,shapeEq.mpr ⟨e,reverseMatch e q⟩⟩))
      exact Or.inr ⟨z,⟨h.1,e,by omega⟩,rfl⟩
    obtain ⟨w,l,g,r⟩ := a.maxed.initial law (Second.live h e) le
    exact Or.inl (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨w,.tail _ l,shapeEq.mpr ⟨r,g⟩⟩))
  have cl : C.card = (x::xs).length := uniqueShapes (joined px sz a).1
  rw [card full,Finset.card_union_of_disjoint sep,cl]

theorem ceilingMax (big : 10 ≤ t) (res : t % 3 ≠ 0) :
    Trio.Maximum (ceiling t) t (tally (ceiling t) - 6) := by
  obtain ⟨lo,x,F,p,h,f,q⟩ := sharp big res
  obtain ⟨xs,a⟩ := best (Q:=Live (ceiling t) [x]) rule (t+1) (fun _ l => l.1.1)
  have eq := count p h f a
  obtain ⟨leg,ok⟩ := joined p h a
  refine ⟨⟨_,leg,ok,by omega⟩,?_⟩
  obtain ⟨ys,b⟩ := best (Q:=ceiling t) rule t (fun _ l => l.1)
  intro us r o
  refine (b.2.2 us r o).trans ?_
  cases ys with
  | nil => exact Nat.zero_le _
  | cons y zs =>
    have py := (b.2.1 y (.head _)).1
    have cy : cost y = t := by
      apply le_antisymm b.1.1
      by_contra! lt
      obtain ⟨w,_,hw,_⟩ := TagPeak.witnesses rule py
      have := hw.2.2
      exact noExtension b (z:=w) ⟨hw.1,by omega⟩ (by omega) hw.2.1 (by omega)
    have c : Front y (SecondCap.table (Lift Three y)) :=
      SecondCap.catalog (s:=cost y+1) rule (fun _ l => l.1) (fun _ l => l.2.2.le)
    have := count py cy c (Second.afterOne b)
    have := lo y _ py cy c
    omega

theorem ceilingActual :
    Trio.Maximum (ceiling Trio.initial) Trio.initial (tally (ceiling Trio.initial) - 6) :=
  ceilingMax (by decide) (by decide)

#print axioms count
#print axioms ceilingMax
#print axioms ceilingActual
end TreeThree.OpeningSix
end
