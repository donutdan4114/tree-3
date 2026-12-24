import TreeThree.DoubleStarTypes
import TreeThree.DoublePlay

/-! Pay the fee for raw images only when the allowance has
increased far enough. The first t-3 original suffix rows are marked. -/
noncomputable section
namespace TreeThree.DoubleStar
open TreeResearch
open ProfileTrees (E)
open RayShape (bush up upIn upSize extend)
open StarWarm (A B J high fitsA more leaves)
open GuardPair (fork left forkSize)
open UnaryWarm (aSize bSize jSize cost3)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open StarSpare (High)
open StarTypes (Two low)
open MixOrder (Both)
open JointPack (Marked)
open ChoiceArm (χ fits)
variable {k n m i s t : Nat} {b c : Bool} {T U V W T' U' V' W' : Tree 1}
  {x y z p q : Trio} {xs ys pre : List Trio}

open FiveRows (rows)
open GlobalExchange (splitLegal)
open TrioNext (Opt)

theorem replace (hk : 6 ≤ k) (eq : t = 3*k+8)
    (play : Play (t+3) (pre++xs)) (ok : ∀ x ∈ pre++xs, Three x)
    (live : ∀ x ∈ pre++xs, Live k x) (marks : ∀ x ∈ pre, Marked k x)
    (size : pre.length+3=t) :
    ∃ ys, Play t ys ∧ (∀ p ∈ ys, Three p) ∧ (pre++xs).length+3 < ys.length := by
  have initial : Play t (rows k) := eq.symm ▸ FiveRows.play hk
  have len : (rows k).length = 5 := rfl
  obtain ⟨l,r,ban⟩ := splitLegal play
  obtain ⟨us,u,lu,seen⟩ := twice (I:=Image k) (t:=t+(rows k).length) (Image.reflect hk) l
    (fun x m => chooseTwo hk (live x (List.mem_append_left _ m)) (marks x m)) (by omega)
  obtain ⟨vs,v,lv,found⟩ := Slot.replay (I:=Image k) (t:=t+(rows k).length+us.length)
    Image.price (Image.reflect hk) r
    (fun x m => chooseOne hk (live x (List.mem_append_right _ m))) (by omega)
  have tail : Play (t+(rows k).length) (us++vs) := by
    apply DecimalExchange.join u v
    intro p a q b e
    obtain ⟨x,g,h⟩ := seen p a
    obtain ⟨y,j,w⟩ := found q b
    exact ban x g y j (Image.reflect hk h w e)
  have images : ∀ p ∈ us++vs, ∃ x ∈ pre++xs, Image k x p := by
    intro p m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨x,g,h⟩ := seen p m
      exact ⟨x,List.mem_append_left _ g,h⟩
    obtain ⟨x,g,h⟩ := found p m
    exact ⟨x,List.mem_append_right _ g,h⟩
  refine ⟨rows k ++ (us++vs),?_,?_,?_⟩
  · apply DecimalExchange.join initial tail
    intro p a q b
    obtain ⟨_,_,h⟩ := images q b
    exact Image.safe hk h a
  · rw [List.forall_mem_append]
    refine ⟨FiveRows.legal hk,?_⟩
    intro p m
    obtain ⟨x,g,h⟩ := images p m
    exact Image.legal hk h (ok x g)
  simp only [List.length_append]
  omega

theorem early (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::y::z::xs))
    (m : p ∈ xs.take (Trio.initial-3)) : Marked k p := by
  obtain ⟨ls,rs,h⟩ := List.append_of_mem m
  have e : xs = ls ++ p::(rs ++ xs.drop (Trio.initial-3)) := by
    conv => lhs; rw [←List.take_append_drop (Trio.initial-3) xs,h,List.append_assoc]
    rfl
  have a := congrArg List.length h
  rw [List.length_take,List.length_append,List.length_cons] at a
  apply JointForce.marked (pre:=z::ls) (xs:=rs ++ xs.drop (Trio.initial-3))
    (x:=x) (y:=y) eq
  · rw [e] at opt
    exact opt
  rw [List.length_cons]
  omega

theorem out (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::y::z::xs))
    (third : Match z ![up (B k),J k,J k]) : False := by
  have hk : 6 ≤ k := by subst k; decide
  have t : Trio.initial = 3*k+8 := by subst k; decide
  have live : ∀ p ∈ xs, Live k p := by
    intro p m
    exact ⟨fun e => opt.1.2.1 p (.tail _ (.tail _ m))
      (TrioNext.law.trans (JointForce.first eq opt).1 e),
      fun e => opt.1.2.2.2.1 p (.tail _ m) (TrioNext.law.trans (JointForce.monoRow eq opt).1 e),
      fun e => opt.1.2.2.2.2.2.1 p m (TrioNext.law.trans third e)⟩
  have ht : 42 ≤ Trio.initial := by decide
  have := BinaryDelay.reach ht
  have bound := BinaryDelay.length ht opt
  simp only [List.length_cons] at bound
  obtain ⟨ys,play,ok,gain⟩ := replace (pre:=xs.take (Trio.initial-3))
    (xs:=xs.drop (Trio.initial-3)) hk t
    (by rw [List.take_append_drop]; exact opt.1.2.2.2.2.2.2)
    (by rw [List.take_append_drop]; exact fun p m => opt.2.1 p (.tail _ (.tail _ (.tail _ m))))
    (by rw [List.take_append_drop]; exact live)
    (fun _ m => early eq opt m) (by rw [List.length_take]; omega)
  rw [List.take_append_drop] at gain
  have h := opt.2.2 _ play ok
  simp only [List.length_cons] at h
  omega

theorem third (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::y::z::xs)) :
    Both z ![bush (k+3),J k,J k] := by
  obtain ⟨b,h⟩ := JointForce.third eq opt
  cases b
  · exact h
  exact (out eq opt h.1).elim

#print axioms replace
#print axioms early
#print axioms out
#print axioms third
end TreeThree.DoubleStar
end
