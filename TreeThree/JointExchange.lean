import TreeThree.JointMarked
import TreeThree.JointWarm
import TreeThree.JointQuiet
import TreeThree.TwoRows

/-! Either an additive replacement or a linearly priced repetition
wins the same exchange. The second move is an additional constraint. -/
noncomputable section
namespace TreeThree.JointForce
open TreeResearch
open ProfileTrees (E)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open TrioNext (Opt)
open StarWarm (A B J leaves)
open StarDelay (cut)
open StarSpare (High)
open MixOrder (Both)
open JointPack (Marked)
open MixedDelay (copies)
open JointWarm (Good CodeWith)
variable {k : Nat} {x y z u : Trio} {P M T U V : Tree 1} {xs pre : List Trio}

set_option exponentiation.threshold 1000

def After (k : Nat) (P : Tree 1) (u : Trio) :=
  ∀ ⦃x y pre z xs⦄, Opt Trio.initial Three (x::y::(pre ++ z::xs)) →
    Match y ![P,J k,J k] → pre.length + 2 < cut Trio.initial → ¬ Match z u

theorem exchange {I : Trio → Trio → Prop} (eq : k = leaves-1)
    (pick : ∀ x, ¬ Match ![B k,B k,A k] x → ¬ Match ![P,J k,J k] x →
      ¬ Match u x → ∃ p, I x p)
    (replay : ∀ {s t ws}, Play s ws → (∀ w ∈ ws, Three w) → (∀ w ∈ ws, ∃ p, I w p) →
      copies*s+2*copies ≤ t → ∃ ys, Play t ys ∧ ws.length ≤ ys.length ∧
      (∀ p ∈ ys, Three p) ∧ ∀ p ∈ ys, ∀ q, Good k q → ¬ Match q p) :
    After k P u := by
  intro x y pre z xs opt second early h
  subst k
  obtain ⟨ws,start,allowed,len,stay⟩ := JointWarm.actual
  obtain ⟨room,long⟩ := MixedDelay.room (by decide : 601 ≤ Trio.initial) early len
  have suf := (TrioNext.Opt.suffix (pre:=x::y::pre) (tail:=z::xs) opt)
  have has : ∀ w ∈ xs, ∃ p, I w p := by
    intro w m
    have l := (suf.2.1 w (List.mem_cons_of_mem _ m)).2
    exact pick w (fun e => l x (.head _) (TrioNext.law.trans (StarOpening.first opt).1 e))
      (fun e => l y (.tail _ (.head _)) (TrioNext.law.trans second e))
      (fun e => suf.1.2.1 w m (TrioNext.law.trans h e))
  obtain ⟨ys,ok,size,permit,sep⟩ := replay suf.1.2.2
    (fun w m => (suf.2.1 w (List.mem_cons_of_mem _ m)).1) has room
  have play : Play Trio.initial (ws++ys) :=
    DecimalExchange.join start ok (fun a m b n => sep b n a (stay a m))
  have cap := opt.2.2 _ play (List.forall_mem_append.mpr ⟨allowed,permit⟩)
  simp only [List.length_append,List.length_cons] at cap
  omega

theorem add {I} (eq : k = leaves-1) (code : CodeWith k P u I) : After k P u := by
  apply exchange eq code.choose
  intro s t ws ok allow has room
  have pos : 20*(3*(leaves-1)+8) ≤ copies := by decide
  have fit : s+20*(3*k+8) ≤ t := by
    have := Nat.le_mul_of_pos_left s MixedDelay.positive
    subst k
    omega
  obtain ⟨ys,play,l,seen⟩ := Slot.replay code.price code.reflect ok has fit
  refine ⟨_,play,l.ge,?_,?_⟩
  · intro p m
    obtain ⟨w,n,h⟩ := seen p m
    exact code.legal h (allow w n)
  intro p m q g
  obtain ⟨w,n,h⟩ := seen p m
  exact code.separate h g

theorem repeatCode {I} (eq : k = leaves-1) (kit : JointPack.Kit k P u I) :
    After k P u := by
  have big : 6 ≤ k := by subst k; decide
  have fee : 2*(k+3)+2 ≤ copies := by subst k; decide
  apply exchange eq kit.chooseImage
  intro s t ws ok allow has room
  obtain ⟨ys,play,l,seen⟩ := PrefixReplay.replay (kit.bound fee) (kit.reflect big) rfl ok has room
  refine ⟨_,play,by rw [l]; exact Nat.le_mul_of_pos_left _ MixedDelay.positive,?_,?_⟩
  · intro p m
    obtain ⟨w,n,g,r,j,rfl⟩ := seen p m
    exact StarTypes.padThree (kit.legal big r (allow w n)) j
  intro p m q g
  obtain ⟨w,n,s,r,j,rfl⟩ := seen p m
  exact kit.separate big r g j

#print axioms exchange
#print axioms add
#print axioms repeatCode
end TreeThree.JointForce
end
