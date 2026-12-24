import TreeThree.MarkedOffer

/-! After removing the compulsory stars the full marked part and
the remaining unmarked part are optimal in their own games. -/
noncomputable section
namespace TreeThree.MarkedCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush up upIn upSize)
open StarWarm (A B J leaves high fitsA)
open UnaryWarm (aSize bSize jSize Quiet cost3)
open GuardPair (fork left forkSize)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt)
open JointPack (Marked)
open StarSpare (High)
open MixOrder (Both)
variable {k s r : Nat} {C V L T W U : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}

def Early (k : Nat) (x : Trio) := Permit k x ∧ Marked k x

theorem suffix (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::xs)) :
    Opt (Trio.initial+1) (Permit k) xs := by
  have h := JointForce.first eq opt
  have permits : TrioNext.Live Three [x] = Permit k := by
    funext y
    apply propext
    refine ⟨fun a => ⟨a.1,fun e => a.2 x (.head _) (TrioNext.law.trans h.1 e)⟩,?_⟩
    rintro ⟨ok,m⟩
    refine ⟨ok,?_⟩
    intro z l e
    rw [List.mem_singleton.mp l] at e
    exact m (TrioNext.law.trans h.2 e)
  rw [←permits]
  exact TrioNext.Opt.suffix (pre:=[x]) opt

theorem atCut (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::(pre++y::xs)))
    (miss : ¬ Marked k y) : 2*Trio.initial ≤ Trio.initial+1+pre.length ∧
    ∀ p ∈ xs, ¬ Match ![J k,J k,J k] p := by
  cases pre with
  | nil =>
    have a := JointForce.monoRow eq opt
    have h : Marked k ![J k,J k,J k] := fun i => .inr (JointWarm.allJ k i)
    exact (miss (h.map a.2)).elim
  | cons z ls =>
    have o : Opt Trio.initial Three (x::z::(ls++y::xs)) := opt
    have h := JointForce.monoRow eq o
    refine ⟨?_,fun p m e => o.1.2.2.2.1 p (List.mem_append_right _ (.tail _ m))
      (TrioNext.law.trans h.1 e)⟩
    rw [List.length_cons]
    by_contra! early
    exact miss (JointForce.marked (pre:=ls) (z:=y) (xs:=xs) eq o (by omega))

theorem split (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::xs)) :
    ∃ pre tail, xs = pre++tail ∧ Opt (Trio.initial+1) (Early k) pre ∧
      Opt (Trio.initial+1+pre.length) (Later k) tail := by
  have hk : 6 ≤ k := by subst k; decide
  apply TrioCutOpt.cut (H:=Marked k) (fun a b => a.map b) (expand hk) (suffix eq opt)
  rintro pre y rest rfl prior miss z m mark
  obtain ⟨large,ex⟩ := atCut eq opt miss
  have sub := TrioNext.Opt.suffix (pre:=pre) (tail:=y::rest) (suffix eq opt)
  exact affordable eq large prior sub miss ex (sub.2.1 _ (.tail _ m)) mark

#print axioms suffix
#print axioms atCut
#print axioms split
end TreeThree.MarkedCut
end
