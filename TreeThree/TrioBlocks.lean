import TreeThree.TrioCut

/-! Each of the three phases has a compulsory least final tree.
The first tree in each phase spends its entire budget. -/
namespace TreeThree.Trio
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open T5 (frame arms high)
open EightCover (two)
open MixedOrder (Fits frameEnter frameMatch)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total matchRoot upGreen highGreen highSize)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open Phase (Best)

variable {w A D X Y Z : Bi} {T U V : Small.Bi} {a b : Fin 3 → Bi}
  {t k j n : Nat} {xs : List Small.Bi}

open TrioPrune (full half fullSize halfSize)
open GoucherRuns (weak)

def Span (t : Nat) (P : Small.Bi → Prop) (L : Bi) (xs : List Small.Bi) :=
  Best t P xs ∧ (xs.map Tree.n).head? = some t ∧
  ∃ pre T, xs = pre ++ [T] ∧ SameTree L T ∧ T.n = L.nodes.length

theorem span {P : Small.Bi → Prop} (c : P (real X)) (cheap : (real X).n ≤ t)
    (least : ∀ U, P U → E (real X) U) (ext : Phase.Extends P)
    (opt : Best t P xs) : Span t P X xs := by
  obtain ⟨pre,T,eq,_,n,l,r⟩ := LastStar.least c least opt (by omega)
  obtain ⟨_,U,ys,rfl,f⟩ := Phase.block ext opt c cheap
  exact ⟨opt,by simp [f],pre,T,eq,⟨r,l⟩,n⟩

theorem grow {P : Small.Bi → Prop} (ext : Phase.Extends P) (X : Bi) :
    Phase.Extends (fun U => P U ∧ E (real X) U) := by
  rintro T ⟨h,e⟩
  obtain ⟨U,g,n,m⟩ := ext T h
  exact ⟨U,⟨g,ProfileTrees.law.trans e m⟩,n,m⟩

theorem spanThree (s : Payload w) (big : 25 ≤ t) (opt : Best t (AllThree w) xs) :
    Span t (AllThree w) (full w) xs := by
  have least : AllThree w (real (full w)) :=
    ⟨TrioPrune.fullTriple w,(NativeBranches.exact ..).mp (EChain.self _)⟩
  exact span least (by rw [fullSize s]; omega) (fun _ h => h.2) (grow (Eleven.expand s) _) opt

theorem spanBoth (s : Payload w) (big : 25 ≤ t) (opt : Best t (Both w) xs) :
    Span t (Both w) (half w) xs := by
  have least : Both w (real (half w)) := by
    refine ⟨?_,(NativeBranches.exact ..).mp (EChain.self _)⟩
    rw [←pairIff s]
    refine ⟨TrioPrune.halfTriple w,?_⟩
    intro e
    have h := ProfileTrees.mono e
    rw [fullSize s,halfSize s] at h
    omega
  exact span least (by rw [halfSize s]; omega) (fun _ h => h.2) (grow (pairExtend s) _) opt

theorem spanSingle (s : Payload w) (big : 25 ≤ t) (opt : Best t (Single w) xs) :
    Span t (Single w) (root w (last (leaf C))) xs := by
  have small : (real (root w (last (leaf C)))).n = 8 := lastSize s _
  refine span (singleReal w Eight.green) (by omega) ?_ (singleExtend s) opt
  rintro U ⟨X,c,h⟩
  exact ProfileTrees.law.trans (singleLift w (DModel.green c)) h.1

theorem blocks (s : Payload w) (big : 25 ≤ t) (opt : Best t (Triple w) xs) :
    ∃ us vs zs, xs = us ++ vs ++ zs ∧ Span t (AllThree w) (full w) us ∧
      Span (t+us.length) (Both w) (half w) vs ∧
      Span (t+us.length+vs.length) (Single w) (root w (last (leaf C))) zs ∧
      zs.length = weak (t+us.length+vs.length-8) := by
  obtain ⟨us,tail,rfl,u,v⟩ := cut s big opt
  rw [←u.2.2] at v
  obtain ⟨vs,zs,rfl,b,c⟩ := cutPair s (by omega) v
  rw [←b.2.2] at c
  refine ⟨us,vs,zs,(List.append_assoc ..).symm,spanThree s big u,spanBoth s (by omega) b,
    spanSingle s (by omega) c,c.2.2.trans ?_⟩
  rw [←singleLength s,Nat.sub_add_cancel (by omega : 8 ≤ t+us.length+vs.length)]

#print axioms blocks

theorem Span.ends {P : Small.Bi → Prop} (h : Span t P X xs) :
    (xs.map Tree.n).head? = some t ∧ (xs.map Tree.n).getLast? = some X.nodes.length := by
  obtain ⟨_,u,pre,T,rfl,_,n⟩ := h
  exact ⟨u,by simp [n]⟩

#print axioms Span.ends

end TreeThree.Trio
