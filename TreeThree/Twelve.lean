import TreeThree.ElevenFinal
import TreeThree.Young
import TreeThree.StarFirst

/-! Every nonstar start loses in the one-colour game at allowance four.
The first varying side in a longest three-colour play is therefore forced. -/
namespace TreeThree.Twelve
open TreeResearch GlobalExchange
open NativeBranches FundingShapes
open Small (E)
open MarkedNext (SameTree)
open GoucherRuns (weak)
open MultiOrder (Only mono paint)
open QuadPhase (Free OptimalGreen rack)
open StarFirst (star)
open FriedmanOrderBridge (TREE)
open TenOpening (row parts)

variable {p Y T U : Small.Bi} {w : Bi} {xs : List Small.Bi}

theorem small (ok : TreeLegal 4 (T::xs)) (all : ∀ V ∈ T::xs, Only 1 V)
    (bad : ¬ SameTree star T) : (T::xs).length ≤ 196604 := by
  obtain ⟨ys,h,eq⟩ := StarFirst.project ok all bad
  have len := Young.bound h
  rw [eq] at len
  exact Nat.succ_le_succ len

theorem first (best : OptimalGreen (T::xs)) : SameTree star T := by
  by_contra bad
  have h := small best.1 best.2.1 bad
  rw [best.2.2] at h
  have := GreenStem.giroux
  omega

theorem weakFirst {A : TreeResearch.Tree 1} {us} (ok : TreeLegal 4 (A::us))
    (bad : ¬ SameTree star (mono (1 : Fin 2) A)) : (A::us).length ≤ 196604 := by
  have h : TreeLegal 4 ((A::us).map (mono (1 : Fin 2))) :=
    transfer _ (fun e => (MultiOrder.monoOrder ..).mp e) (fun _ => Nat.le_refl _) ok
  have all : ∀ V ∈ (A::us).map (mono (1 : Fin 2)), Only 1 V := by
    intro V m
    obtain ⟨B,_,rfl⟩ := List.mem_map.mp m
    exact fun _ => rfl
  rw [←List.length_map (f:=mono (1 : Fin 2))]
  exact small h all bad

theorem choose (s : Shift.Payload w) (best : Phase.Best 12 (Free w) xs) :
    ∃ H rest, xs = H::rest ∧ H.n = 12 ∧ SameTree (rack w star) H := by
  have len := best.2.2.trans (QuadPhase.twelve s)
  cases xs with
  | nil =>
    have := GreenStem.giroux
    simp only [List.length_nil] at len
    omega
  | cons H rest =>
    have same := QuadPhase.forced (X:=star) s best first
    refine ⟨H,rest,rfl,?_,same⟩
    rw [←same.size,QuadPhase.rackSize s]
    rfl

theorem starts (s : Shift.Payload w) (h : Eleven.layout w xs) :
    ∃ T U H rest, xs = T::U::H::rest ∧
      T.n = 10 ∧ SameTree (Eleven.blades w 5) T ∧
      U.n = 11 ∧ SameTree (Eleven.Target w) U ∧
      H.n = 12 ∧ SameTree (rack w star) H := by
  obtain ⟨T,U,quads,trios,rest,_,rfl,t,a,u,b,q,_⟩ := h
  obtain ⟨H,tail,rfl,v,c⟩ := choose s q
  exact ⟨T,U,H,_,rfl,t,a,u,b,v,c⟩

theorem optimal {moves : List (TreeResearch.Tree 3)}
    (legal : TreeLegal 1 moves) (opt : moves.length = TREE 3) :
    ∃ (first : TreeResearch.Tree 3) (d : Fin 3) (ys : List Small.Bi) (a : Fin 2)
      (front : List Small.Bi) (T U H : Small.Bi) (rest : List Small.Bi)
      (last : List (TreeResearch.Tree 1)) (p Y : Small.Bi) (w : Bi),
      moves = first :: ys.map (OpeningEquivalence.includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint a 1) = (front ++ T::U::H::rest) ++ last.map (mono 1) ∧
      Shift.Order p Y w ∧ row p Y w front ∧ front.length = 8 ∧
      T.n = 10 ∧ SameTree (Eleven.blades w 5) T ∧
      U.n = 11 ∧ SameTree (Eleven.Target w) U ∧
      H.n = 12 ∧ SameTree (rack w star) H ∧
      Eleven.layout w (T::U::H::rest) ∧ parts p Y w (T::U::H::rest) ∧
      Phase.Divided 0 (front ++ T::U::H::rest) last := by
  obtain ⟨first,d,ys,a,front,tail,last,p,Y,w,eq,size,pure,v,r,b,len,h,c,div⟩ :=
    Eleven.optimal legal opt
  obtain ⟨T,U,H,rest,rfl,t,e,u,f,z,g⟩ := starts r.payload h
  exact ⟨first,d,ys,a,front,T,U,H,rest,last,p,Y,w,eq,size,pure,v,r,b,len,
    t,e,u,f,z,g,h,c,div⟩

#print axioms weakFirst
#print axioms optimal
end TreeThree.Twelve
