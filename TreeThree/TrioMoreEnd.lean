import TreeThree.TrioMoreLength

/-! Every best play in the two larger groups has mandatory terminal
sizes at its internal boundaries, even when the smallest trees differ. -/
namespace TreeThree.TrioMore
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open T5 (frame arms high)
open EightCover (two)
open MixedOrder (Fits frameEnter)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total matchRoot upGreen highGreen highSize)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open Phase (Best)
open Trio

variable {w A D X Y Z : Bi} {T U V : Small.Bi} {a b : Fin 3 → Bi}
  {t k j n : Nat} {xs : List Small.Bi}


theorem terminal {H L : Small.Bi → Prop} (base : SmallBase n H L)
    (opt : Best t (Outside H (Down L)) xs) (nonempty : xs ≠ []) :
    (xs.map Tree.n).getLast? = some n := by
  suffices ∀ (pre : List Small.Bi) (T : Small.Bi), xs = pre ++ [T] →
      (xs.map Tree.n).getLast? = some n from
    this _ _ (List.dropLast_append_getLast nonempty).symm
  rintro pre T rfl
  have h := opt.2.1 T (List.mem_append_right _ (.head _))
  obtain ⟨P,m,e,high,keep⟩ := base T h.1 h.2
  have l := ProfileTrees.mono e
  have g : T.n ≤ n := by
    by_contra! bad
    obtain ⟨_,leg,cross⟩ := splitLegal opt.1
    have one : TreeLegal (t+(pre++[T]).length) [P] := ⟨by
      have := leg.1
      rw [List.length_append]
      omega,by simp,trivial⟩
    have run := DecimalExchange.join opt.1 one (by
      intro U a V b f
      obtain rfl := List.mem_singleton.mp b
      rcases List.mem_append.mp a with c|c
      · exact cross _ c T (.head _) (ProfileTrees.law.trans f e)
      obtain rfl := List.mem_singleton.mp c
      have := ProfileTrees.mono f
      omega)
    have cap := (peakSpec t (Outside H (Down L))).2 _ run (by
      intro U a
      rcases List.mem_append.mp a with b|b
      · exact opt.2.1 _ b
      obtain rfl := List.mem_singleton.mp b
      exact ⟨keep _ (ProfileTrees.law.refl _) e,high⟩)
    rw [List.length_append,←opt.2.2] at cap
    exact Nat.not_succ_le_self _ cap
  have size : T.n = n := by omega
  simp [size]

open GoucherRuns (weak)

noncomputable def rowLength (t : Nat) := weak (t + pair t - 4) - 1
noncomputable def afterTriple (t : Nat) := t + triple t - 1

theorem inc {ns : List Nat} (h : BandSizes ns t k n) :
    BandSizes (ns.map (· + 1)) (t+1) k (n+1) := by
  simp [BandSizes,List.head?_map,List.getLast?_map,h.1,h.2.1,h.2.2]

theorem middleSizes (s : Payload w) (big : 26 ≤ t) (opt : Best (t+5) (Both w) xs) :
    ∃ a b : List Nat, xs.map Tree.n = a ++ b ∧ BandSizes a (t+5) (pair t) 12 ∧
      BandSizes b (t+5+pair t) (rowLength t) 10 := by
  obtain ⟨pre,tail,rfl,p,q⟩ := cutMiddle s (by omega) opt
  have l := p.2.2.trans (pairEq s t)
  have r := lastLength s (t:=t+5+pre.length) (by omega)
  rw [←q.2.2,show t+5+pre.length-9 = t+pair t-4 by omega] at r
  let X := DPrelude.green 2
  have cheap : LargePair w (real (root w (low X X))) :=
    (largePairIff s).mpr ⟨X,X,plain.clear,plain.clear,by decide,by decide,idTree _⟩
  obtain ⟨V,vs,rfl⟩ := Phase.starts p cheap (by
    change (root w (low X X)).nodes.length ≤ _
    rw [lowSize s,show X.nodes.length = 3 by rfl]
    omega)
  obtain ⟨_,U,us,rfl,eq⟩ := Phase.block (lastExtend s) q
    (lastOf Eight.stem (by decide : 2 ≤ edge.nodes.length) w) (by
      change (root w (low edge edge)).nodes.length ≤ _
      rw [lowSize s,show edge.nodes.length = 2 by rfl]
      omega)
  obtain ⟨hh,hl⟩ := (spanBoth s (by omega) opt).ends
  have n : (TrioPrune.half w).nodes.length = 10 := TrioPrune.halfSize s
  rw [n] at hl
  refine ⟨_,_,List.map_append,⟨by rwa [List.length_map],?_,terminal (pairBase s) p (by simp)⟩,
    ?_,?_,?_⟩
  · simpa using hh
  · rw [List.length_map,rowLength,←r,Nat.add_sub_cancel]
  · rw [←l]
    exact congrArg some eq
  rw [List.map_append,List.getLast?_append] at hl
  have someLast := List.getLast?_eq_getLast (l:=(U::us).map Tree.n) (by simp)
  rw [someLast] at hl ⊢
  exact hl

theorem thickSizes (s : Payload w) (big : 27 ≤ t) (opt : Best (t+5) (AllThree w) xs) :
    ∃ a b c : List Nat, xs.map Tree.n = a ++ b ++ c ∧
      BandSizes a (t+5) (triple t) 14 ∧
      BandSizes b (t+5+triple t) (pair (afterTriple t)) 13 ∧
      BandSizes c (t+5+triple t+pair (afterTriple t)) (rowLength (afterTriple t)) 11 := by
  obtain ⟨pre,tail,rfl,p,q⟩ := cutThick s (by omega) opt
  let X := DPrelude.green 2
  have cheap : LargeTriple w (real (root w (fun _ => X))) :=
    (largeTripleIff s).mpr ⟨_,fun _ => plain.clear,fun _ => (by decide : 3 ≤ X.nodes.length),idTree _⟩
  have ne : pre ≠ [] := by
    obtain ⟨V,vs,rfl⟩ := Phase.starts p cheap (by
      change (root w (fun _ => X)).nodes.length ≤ _
      rw [rootSize s,total,show X.nodes.length = 3 by rfl]
      omega)
    simp
  have head : (pre.map Tree.n).head? = some (t+5) := by
    have h := (spanThree s (by omega) opt).ends.1
    cases pre with
    | nil => contradiction
    | cons => simpa using h
  have l := p.2.2.trans (tripleEq s t)
  have e : t+5+triple t = afterTriple t+5+1 := by unfold afterTriple; omega
  have bnd : 26 ≤ afterTriple t := by unfold afterTriple; omega
  rw [l,e] at q
  obtain ⟨ys,y,_,eq⟩ := shift s q
  obtain ⟨b,c,m,r,v⟩ := middleSizes s bnd y
  refine ⟨pre.map Tree.n,b.map (·+1),c.map (·+1),?_,⟨by rwa [List.length_map],head,terminal (tripleBase s) p ne⟩,?_,?_⟩
  · have f := congrArg (List.map (fun i : Nat => i+1)) m
    simp only [List.map_map,Function.comp_def,List.map_append] at f
    rw [List.map_append,eq,f,List.append_assoc]
  · rw [e]
    exact inc r
  rw [e,Nat.add_right_comm (afterTriple t + 5) 1]
  exact inc v

#print axioms terminal
#print axioms middleSizes
#print axioms thickSizes
end TreeThree.TrioMore
