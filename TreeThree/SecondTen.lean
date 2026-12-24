import TreeThree.SecondMixed
import TreeThree.SecondMenu

/-! Predetermined tests of cost t+2 suffice for a proposed first move
at the actual Three allowance. Each test queries a shape up to mutual
embedding, without assuming a specific ordering of arms. -/
noncomputable section
namespace TreeThree.SecondProbe
open TreeResearch GlobalExchange TrioNext TagTail
open QuadPhase (Trio Match cost Play)
open ProfileTrees (E)
open TrioMore (Pair Three pair triple)
open Profile (Ready Present Maxed)
open TagPeak (Lift)
open scoped Classical
variable {x y z w : Trio} {xs ys : List Trio} {t s b : Nat} {P : Trio → Prop}
variable {i j k : Fin 3} {A B : Tree 1}
open Second (Top)
open SecondRay (Step)
open SecondLift (liftAt critical hit countMono)
open RayShape (up node split)

def Tests (P : Trio → Prop) (z : Trio) :=
  ∃ probes : List Trio, probes.length ≤ 10 ∧
    (∀ a ∈ probes, Good P z a) ∧
    ∀ x y xs, Opt (cost z) P (x::y::xs) →
      (shape x = shape z ↔ ∀ a ∈ probes, ¬ Present Match (x::y::xs) a)

theorem ten (r : Rule P b) (pz : P z) (top : Top z i)
    (small : 3 ≤ (z j).n) (lt : (z j).n < (z i).n) : Tests P z := by
  have big : 4 ≤ (z i).n := by omega
  obtain ⟨A,B,a,b',both⟩ := twice (T:=z i) (by omega)
  obtain ⟨C,D,c,d,ec,ed,diff,_⟩ := RayShape.separate small
  have sc : Step (z j) C := ⟨ec,c⟩
  have sd : Step (z j) D := ⟨ed,d⟩
  obtain ⟨L,len,step,doub,one⟩ := SecondMenu.menu big
  have menu : Menu (z i) L := by
    refine ⟨step,?_⟩
    intro R S h m l
    rcases lt_or_eq_of_le h with g|g
    · exact doub _ _ g l
    exact one _ _ g.symm m l
  let probes := put z i A :: put z i B ::
    (L.map (fun U => mixed z i j U C) ++ L.map (fun U => mixed z i j U D))
  have all (w) (h : w ∈ probes) : Good P z w := by
    simp only [probes,List.mem_cons,List.mem_append,List.mem_map] at h
    rcases h with rfl|rfl|⟨U,l,rfl⟩|⟨U,l,rfl⟩
    · exact twiceLift r pz (by omega) a
    · exact twiceLift r pz (by omega) b'
    · exact mixedGood r pz small lt (menu.1 _ l) sc
    exact mixedGood r pz small lt (menu.1 _ l) sd
  refine ⟨probes,by simp only [probes,List.length_cons,List.length_append,List.length_map]; omega,
    all,?_⟩
  intro x y xs opt
  constructor
  · intro h w mem present
    have f := all w mem
    exact (Second.firstOut opt w f.1 f.2.2 present) (law.trans (shapeEq.mp h).1 f.2.1)
  intro absent
  have eq := TagPeak.full r opt.maxed (.head _) (TagPeak.headReady opt)
  have cy := Second.secondCost r opt
  by_cases h : Match x z
  · exact shapeEq.mpr ⟨h,reverseMatch h eq⟩
  have blocked (w) (m : w ∈ probes) : Match x w ∨ Match y w := by
    have f := all w m
    by_cases u : Match x w
    · exact Or.inl u
    exact Or.inr (Classical.byContradiction fun g =>
      absent w m ((Second.selected opt f.1 f.2.2).mpr ⟨u,g⟩))
  obtain ⟨⟨R,le,miss,gap⟩,⟨k,large⟩⟩ := forced top (by omega) eq
    (show cost z < cost y by omega) h both (blocked _ (.head _)) (blocked _ (.tail _ (.head _)))
  obtain ⟨U,l,V,v,ex,ey⟩ := mixedFree top lt menu sc sd diff le miss gap large
  have mem : mixed z i j U V ∈ probes := by
    refine .tail _ (.tail _ (List.mem_append.mpr ?_))
    rcases v with rfl|rfl
    · exact Or.inl (List.mem_map.mpr ⟨_,l,rfl⟩)
    exact Or.inr (List.mem_map.mpr ⟨_,l,rfl⟩)
  exact (ey ((blocked _ mem).resolve_left ex)).elim

theorem three (pz : Three z) (res : cost z % 3 ≠ 0) : Tests Three z := by
  obtain ⟨i,top⟩ := Second.topExists z
  obtain ⟨j,lt⟩ : ∃ j, (z j).n < (z i).n := by
    by_contra! h
    have e (j) := le_antisymm (top j) (h j)
    simp only [cost,e 0,e 1,e 2] at res
    omega
  exact ten (b:=9) (.inr ⟨rfl,rfl⟩) pz top (pz j) lt

theorem actual (pz : Three z) (sz : cost z = Trio.initial) : Tests Three z :=
  three pz (by rw [sz]; decide)

#print axioms ten
#print axioms three
#print axioms actual
end TreeThree.SecondProbe
end
