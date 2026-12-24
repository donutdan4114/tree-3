import TreeThree.NinePrefix
import TreeThree.NineForms

/-! The ten frames with only green sides from the twelve-move prefix
also fit two turns earlier. Each has at least three side arms. -/
namespace TreeThree.NinePurePrefix
open TreeResearch NativeBranches FundingShapes
open Shift (Payload)
open T5 (frame arms)
open Nine (Allowed)

variable {p Y : Small.Bi} {z w T H : Bi} {n : Nat} {xs : Fin n → Bi}

private def row (z x y : Bi) := frame z (arms x (EightCover.two y (leaf C)))

def front (z : Bi) : List Bi :=
  let g := leaf C
  let gg := unary C g
  let chain := unary C gg
  [frame z (Greens.gs 4),row z gg gg,row z (unary C chain) g,
    row z (unary C T5.forkTop) g,row z (fork C gg g) g,row z T5.starTop g,
    row z T5.forkTop g,row z chain g,row z gg g,row z g g]

theorem length (z : Bi) : (front z).length = 10 := rfl

theorem sub (m : T ∈ front z) : T ∈ NinePrefix.front z :=
  .tail _ (.tail _ m)

theorem mark (m : T ∈ front z) : Enters z T :=
  NinePrefix.mark (sub m)

theorem valid (r : Shift.Order p Y w) (m : T ∈ front (unary B w)) :
    Allowed p Y w (real T) :=
  NinePrefix.valid r (sub m)

theorem root (s : Payload w) (m : T ∈ front (unary B w)) : ¬ Enters T (unary B w) :=
  NinePrefix.root s (sub m)

theorem single (s : Payload w) (m : T ∈ front (unary B w)) : ¬ Enters T (unary C (unary B w)) :=
  NinePrefix.single s (sub m)

theorem clean (s : Payload w) (m : T ∈ front (unary B w)) (c : Shift.Clean H) :
    ¬ Enters T H :=
  fun e => c.avoid s (EJ.into (mark m) e)

theorem pair (s : Payload w) (m : T ∈ front (unary B w))
    (lim : Enters (unary B w) H → Enters H (unary B w)) :
    ¬ Enters T (T5.pair (unary B w) H) :=
  NinePrefix.pair s (sub m) lim

theorem two (s : Payload w) (m : T ∈ front (unary B w)) (le : n ≤ 2)
    (lim : ∀ i, Enters (unary B w) (xs i) → Enters (xs i) (unary B w)) :
    ¬ Enters T (frame (unary B w) xs) := by
  obtain ⟨k,ys,rfl,wide⟩ : ∃ k, ∃ ys : Fin k → Bi, T = frame (unary B w) ys ∧ 3 ≤ k := by
    simp only [front,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨4,_,rfl,by decide⟩
    all_goals unfold row; exact ⟨3,_,rfl,by decide⟩
  intro e
  have := (EightGreen.shortMatch s.size lim e).le
  omega

private def fits : Nat → List Bi → Prop
  | _,[] => True
  | t,x::xs => x.nodes.length ≤ t ∧ fits (t+1) xs

private theorem shift {xs : List Bi} {t : Nat} (ok : TreeLegal (t+2) (xs.map real))
    (h : fits t xs) : TreeLegal t (xs.map real) := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih => exact ⟨h.1,ok.2.1,ih ok.2.2 h.2⟩

theorem play (s : Payload w) : TreeLegal 9 ((front (unary B w)).map real) := by
  have late : TreeLegal 11 ((front (unary B w)).map real) := (NinePrefix.play s).2.2.2.2
  apply shift late
  simp only [front,fits,row,T5.frameSize s.size]
  decide

#print axioms valid
#print axioms two
#print axioms play
end TreeThree.NinePurePrefix
