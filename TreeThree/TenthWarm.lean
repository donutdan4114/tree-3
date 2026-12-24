import TreeThree.TenthReplay

/-! An extra green leaf in each forest turns the old ten-move
prefix into a sequence of width at least four from turn ten.
All three-sided replays therefore fit after this prefix. -/
namespace TreeThree.Tenth
open TreeResearch NativeBranches FundingShapes EJ
open Small (E)
open Shift (Payload)
open T5 (arms frame)
open MixedOrder (Fits frameEnter frameMatch)
open MarkedNext (Wide SameTree)
open DPrelude (green)
open Greens (gs)
open Phase (Best)

variable {p Y T U : Small.Bi} {w z X A D V : Bi} {t k n m : Nat}
  {xs : Fin n → Bi} {ys : Fin m → Bi} {rest : List Small.Bi}

structure Forest where
  n : Nat
  xs : Fin n → Bi
  clear : ∀ i, ¬Has (xs i)
  big : 3 ≤ n

def tree (w : Bi) (xs : Fin n → Bi) := frame (unary B w) xs

def Forest.old (w : Bi) (f : Forest) := tree w f.xs
def Forest.pad (w : Bi) (f : Forest) := tree w (arms (leaf C) f.xs)

theorem sideOrder (s : Payload w) (d : ∀ i, ¬Has (ys i))
    (e : Enters (tree w xs) (tree w ys)) : Fits xs ys :=
  frameMatch s.size (EightGreen.noTag d) e

theorem padPrice (s : Payload w) (f : Forest) :
    (f.pad w).nodes.length ≤ (f.old w).nodes.length + 1 := by
  rw [Forest.pad,Forest.old,tree,tree,T5.frameSize s.size,T5.frameSize s.size]
  simp only [List.finRange,List.map_ofFn]
  simp only [List.ofFn_succ,Function.comp_def,T5.main,T5.slot,List.sum_cons,
    show (leaf C).nodes.length=1 from rfl]
  omega

theorem padOrder (s : Payload w) (f g : Forest) (e : Enters (f.pad w) (g.pad w)) :
    Enters (f.old w) (g.old w) :=
  frameEnter (MixedOrder.cancel (sideOrder s (EightGreen.greenArms g.clear) e)) _

theorem getForest (r : Shift.Order p Y w) (h : Wide p Y w T) :
    ∃ f : Forest, SameTree (f.old w) T := by
  obtain ⟨n,us,c,big,eq⟩ := MarkedNext.wideCases r h
  exact ⟨⟨n,us,c,big⟩,eq⟩

theorem warm (r : Shift.Order p Y w) :
    ∃ moves, TreeLegal 10 moves ∧ moves.length = 10 ∧
      ∀ U ∈ moves, ∃ f : Forest, U = real (f.pad w) := by
  obtain ⟨moves,play,count,each⟩ := run r.payload (Forest.old w) (Forest.pad w)
    (padPrice r.payload) (padOrder r.payload) (NinePurePrefix.play r.payload) (by
      intro U m
      obtain ⟨X,h,rfl⟩ := List.mem_map.mp m
      exact getForest r (MarkedNext.frontWide r h))
  exact ⟨moves,play,count,each⟩

theorem denyTriple {S : Type} (r : Shift.Order p Y w) (opt : Best 10 (Wide p Y w) (T::rest))
    (old : S → Bi) (out : S → Fin 3 → Bi)
    (price : ∀ i, (tree w (out i)).nodes.length ≤ (old i).nodes.length + 9)
    (reflect : ∀ i j, Fits (out i) (out j) → Enters (old i) (old j))
    (clear : ∀ i j, ¬ Has (out i j)) (reps : ∀ U ∈ rest, ∃ i, SameTree (old i) U) : False := by
  obtain ⟨front,first,len,each⟩ := warm r
  obtain ⟨ys,leg,count,all⟩ := run r.payload old (fun i => tree w (out i)) price
    (fun i j h => reflect i j (sideOrder r.payload (clear j) h)) opt.1.2.2 reps
  have fit : TreeLegal (10+front.length) ys := relax leg (by omega)
  have joined := DecimalExchange.join first fit (by
    intro Z m R n e
    obtain ⟨f,rfl⟩ := each Z m
    obtain ⟨i,rfl⟩ := all R n
    have le : f.n+1 ≤ 3 :=
      (sideOrder r.payload (clear i) ((NativeBranches.exact ..).mpr e)).le
    have := f.big
    omega)
  have cap := (GlobalExchange.peakSpec 10 (Wide p Y w)).2 _ joined (by
    intro U m
    rcases List.mem_append.mp m with b|b
    · obtain ⟨f,rfl⟩ := each U b
      exact MarkedNext.wideValid r (EightGreen.greenArms f.clear) (by have := f.big; omega)
    obtain ⟨i,rfl⟩ := all U b
    exact MarkedNext.wideValid r (clear i) (by decide))
  rw [←opt.2.2,List.length_append,List.length_cons] at cap
  omega

#print axioms warm
#print axioms denyTriple
end TreeThree.Tenth
