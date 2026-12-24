import TreeThree.MarkedProduct

/-! The smaller of the two games starts with just one vertex to
distribute above its least triple. Its final move is that minimum. -/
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

theorem finishCost (eq : k = leaves-1) : cost (finish k) = Trio.initial+1 := by
  have t : Trio.initial = 3*k+8 := by subst k; decide
  rw [finish,cost3,jSize,bSize,t]
  omega

theorem last (eq : k = leaves-1) (a : Opt (Trio.initial+2) (Product k) xs) :
    ∃ ls z, xs = ls++[z] ∧ Both z (finish k) := by
  have hk : 6 ≤ k := by subst k; decide
  obtain ⟨z,m,h,l⟩ := a.maxed.initial TrioNext.law (finishOK hk)
    (by rw [finishCost eq]; omega)
  obtain ⟨ls,rs,rfl⟩ := List.append_of_mem m
  have sub := TrioNext.Opt.suffix (pre:=ls) (tail:=z::rs) a
  cases rs with
  | nil => exact ⟨ls,z,rfl,l,h⟩
  | cons w ws =>
    have f := (sub.2.1 w (.tail _ (.head _))).1.least
    exact (sub.1.2.1 w (.head _) (TrioNext.law.trans l f)).elim

set_option exponentiation.threshold 1000 in
theorem stages (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::y::xs)) :
    ∃ pre tail, xs = pre++tail ∧ Opt (Trio.initial+2) (Product k) pre ∧
      Opt (Trio.initial+2+pre.length) (Later k) tail ∧
      StarDelay.cut Trio.initial ≤ pre.length+1 ∧
      ∃ ls z, pre = ls++[z] ∧ Both z (finish k) := by
  have hk : 6 ≤ k := by subst k; decide
  have h := JointForce.monoRow eq opt
  obtain ⟨ps,tail,e,l,r⟩ := split eq opt
  cases ps with
  | nil =>
    rw [List.nil_append] at e
    rw [←e] at r
    have m : Marked k ![J k,J k,J k] := fun i => .inr (JointWarm.allJ k i)
    exact ((r.2.1 _ (.head _)).2 (m.map h.2)).elim
  | cons u us =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    have a : Opt (Trio.initial+2) (Product k) us := by
      rw [←product hk h]
      exact TrioNext.Opt.suffix (pre:=[y]) l
    rw [List.length_cons,show Trio.initial+1+(us.length+1) = Trio.initial+2+us.length by omega] at r
    obtain ⟨ls,z,e,both⟩ := last eq a
    refine ⟨us,tail,rfl,a,r,?_,ls,z,e,both⟩
    have size : (J k).n ≤ 2^590 := by rw [jSize]; subst k; decide
    have d := JointForce.delay eq (MixedWarm.kitX hk).bn size
    change Opt Trio.initial Three (x::y::(us++tail)) at opt
    rw [e,List.append_assoc] at opt
    by_contra! small
    have early : (x::y::ls).length < StarDelay.cut Trio.initial := by
      rw [e,List.length_append,List.length_singleton] at small
      simp only [List.length_cons]
      omega
    exact d (pre:=x::y::ls) (xs:=tail) opt early both.1

theorem length (eq : k = leaves-1) :
    ∃ m n, Trio.Maximum (Product k) (Trio.initial+2) m ∧
      Trio.Maximum (Later k) (Trio.initial+2+m) n ∧
      StarDelay.cut Trio.initial ≤ m+1 ∧ TrioMore.triple Trio.initial = 2+m+n := by
  obtain ⟨xs,play,all,len⟩ := (TrioMore.tripleSpec Trio.initial).1
  have opt := TrioNext.ofMaximum (TrioMore.tripleSpec _) play all len
  have long := BinaryDelay.length (by decide : 42 ≤ Trio.initial) opt
  have bound := BinaryDelay.reach (by decide : 42 ≤ Trio.initial)
  match xs with
  | [] => rw [List.length_nil] at long; omega
  | [_] => rw [List.length_cons,List.length_nil] at long; omega
  | x::y::zs =>
    obtain ⟨pre,tail,e,a,b,h,_⟩ := stages eq opt
    refine ⟨pre.length,tail.length,⟨⟨_,a.1,a.2.1,rfl⟩,a.2.2⟩,⟨⟨_,b.1,b.2.1,rfl⟩,b.2.2⟩,h,?_⟩
    rw [e,List.length_cons,List.length_cons,List.length_append] at len
    omega

#print axioms finishCost
#print axioms last
#print axioms stages
#print axioms length
end TreeThree.MarkedCut
end
