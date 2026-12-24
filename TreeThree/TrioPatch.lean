import TreeThree.TrioCode

/-! Pruning pays most of the fee. Ten decreasing marker moves cover the rest. -/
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

theorem stems (c : ¬Has X) (k : Nat) : ¬Has (stem C k X) ∧ Enters X (stem C k X) ∧
    (stem C k X).nodes.length = X.nodes.length + k := by
  induction k with
  | zero => exact ⟨c,EChain.self _,rfl⟩
  | succ k ih =>
    exact ⟨upGreen ih.1,into ih.2.1 (SevenArms.up _),
      by rw [FundingShapes.stem,T5.unarySize,ih.2.2,Nat.add_assoc]⟩

theorem pads (pad : Nat → Bi) (size : ∀ k, (pad k).nodes.length = t+k)
    (fit : t+n ≤ j+1) :
    ∃ ys, TreeLegal j ys ∧ ys.length=n ∧ ∀ V ∈ ys, ∃ i, i < n ∧ V = real (pad i) := by
  induction n generalizing j with
  | zero => exact ⟨[],trivial,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨ys,ok,len,all⟩ := ih (j:=j+1) (by omega)
    refine ⟨real (pad n)::ys,⟨?_,?_,ok⟩,by simp [len],?_⟩
    · change (pad n).nodes.length ≤ j
      rw [size]; omega
    · intro U m e
      obtain ⟨i,lt,rfl⟩ := all U m
      have h : (pad n).nodes.length ≤ (pad i).nodes.length := ProfileTrees.mono e
      rw [size,size] at h
      omega
    intro V m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨n,Nat.lt_succ_self _,rfl⟩
    obtain ⟨i,lt,rfl⟩ := all V m
    exact ⟨i,by omega,rfl⟩

def Replace (j : Nat) (P : Small.Bi → Prop) (xs : List Small.Bi) :=
  ∃ ys, TreeLegal (j+(j-10)) ys ∧ ys.length = 10 + xs.length ∧ (∀ V ∈ ys, P V)

theorem patch {S : Type} {P : Small.Bi → Prop} (s : Payload w) (big : 25 ≤ j)
    (old out : S → Bi) (pad : Nat → Bi)
    (price : ∀ i, (out i).nodes.length ≤ (old i).nodes.length+(j-1))
    (reflect : ∀ i l, Enters (out i) (out l) → Enters (old i) (old l))
    (cost : ∀ i, (pad i).nodes.length = k+i) (fit : k ≤ j+6)
    (miss : ∀ i l, ¬ E (real (pad i)) (real (out l)))
    (valid : ∀ i, P (real (out i))) (warm : ∀ i, P (real (pad i)))
    (ok : TreeLegal (j+1) xs) (all : ∀ U ∈ xs, ∃ i, SameTree (old i) U) :
    Replace j P xs := by
  obtain ⟨ys,leg,len,each⟩ := Tenth.run s old out price reflect ok all
  obtain ⟨us,pre,m,p⟩ := pads pad cost (j:=j+(j-10)) (n:=10) (by omega)
  have run := DecimalExchange.join pre (relax leg (by omega : j+1+(j-1) ≤ j+(j-10)+us.length)) (by
    intro V v U u
    obtain ⟨i,_,rfl⟩ := p _ v
    obtain ⟨l,rfl⟩ := each _ u
    exact miss i l)
  refine ⟨_,run,by rw [List.length_append,m,len],?_⟩
  intro V v
  rcases List.mem_append.mp v with a|a
  · obtain ⟨i,_,rfl⟩ := p _ a
    exact warm i
  obtain ⟨l,rfl⟩ := each _ a
  exact valid l

#print axioms patch

end TreeThree.Trio
