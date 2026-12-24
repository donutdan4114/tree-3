import TreeThree.UpperShiftWarm
import TreeThree.HyperBound

/-! Encode the shared game after both forbidden fourth moves in a
terminal grammar. In the first coordinate the additional tag-two
restriction keeps all ten preliminary pairs incomparable forward. -/
namespace TreeThree.UpperShift
open TreeResearch GlobalExchange Upper ExtraCap
open NativeBranches (real)
open DModel (Obj view)
open Small (E)
open DGoal (Safe)
open PayloadCode (Free)
open SafeGrowth (Low)
open UpperGhost (P Y order orderP)
variable {a : Code} (p : Pool a 4) {T U : Small.Bi} {n : Nat}

theorem hasY : E DGoal.L Y :=
  ProfileTrees.law.trans T5.chain.require ((NativeBranches.exact ..).mp T5.chain.contains)

theorem admits (h : Safe T) : Fifth.allowed Small.hit P Y T :=
  ⟨h.1,fun e => h.2 (ProfileTrees.law.trans hasY e)⟩

theorem ready (h : Safe T) : Free P (view T) ∧ Free Y (view T) := by
  have sub := (DModel.original h.1.1).2
  exact ⟨fun e => h.1.2 (ProfileTrees.law.trans e sub),
    fun e => (admits h).2 (ProfileTrees.law.trans e sub)⟩

theorem protect (h : Safe T) : Clear a (p.tag 3) (p.emit T) := by
  obtain ⟨b,c⟩ := ready h
  have d := (SixClass.valid order.row (.inl rfl)).1
  have t : E (real (DModel.raw UpperGhost.z)) (SixClass.double UpperGhost.Z) := by
    apply (NativeBranches.exact ..).mp
    exact EJ.into (SevenArms.up _) (SevenArms.up _)
  have l : Free P UpperGhost.z := fun e => d.1.2 (ProfileTrees.law.trans e t)
  have j : Free Y UpperGhost.z := fun e => d.2 (ProfileTrees.law.trans e t)
  refine ⟨p.writeValid order.row.follow b c,?_⟩
  intro e
  have sub := (NativeBranches.exact ..).mp (p.writeReflect order.row.follow orderP l b j c e)
  exact h.2 (ProfileTrees.law.trans T5.chain.require
    (ProfileTrees.law.trans sub (DModel.original h.1.1).2))

def second : Obj := .blue (DPrelude.green 1) (EChain.blue_not_stem _ 1)

theorem protectLow (h : Low T) : ¬ Emb (tip (p.tag 2)) (p.emit T) := by
  obtain ⟨b,c⟩ := ready h.1
  have l : Free P second := fun e => absurd (ProfileTrees.mono e) (by decide : ¬4≤3)
  have j : Free Y second := fun e => absurd (ProfileTrees.mono e) (by decide : ¬5≤3)
  intro e
  have sub := (NativeBranches.exact ..).mp (p.writeReflect order.row.follow orderP l b j c e)
  exact h.2 (ProfileTrees.law.trans sub (DModel.original h.1.1.1).2)

theorem reflect (h : Safe T) (k : Safe U) (e : Emb (p.emit T) (p.emit U)) : E T U := by
  obtain ⟨b,c⟩ := ready h
  obtain ⟨d,f⟩ := ready k
  have sub := (NativeBranches.exact ..).mp (p.writeReflect order.row.follow orderP b d c f e)
  exact ProfileTrees.law.trans (DModel.original h.1.1).1
    (ProfileTrees.law.trans sub (DModel.original k.1.1).2)

theorem small (h : Safe T) : cost (p.emit T) ≤ T.n :=
  (p.size order.row.follow _ (ready h).1 (ready h).2).trans (DModel.size h.1.1).le

theorem warmAvoid (h : Low T) {w : Two} (m : w∈warm p) :
    ¬ Emb w.1 (bud (p.emit T)) := by
  obtain ⟨i,j,pos,rfl⟩ := warmMem p m
  have sub (n : Nat) : Emb (tip (p.tag 2)) (rod p n) := by
    induction n with
    | zero => exact ExtraCap.self (cleanTag p).1
    | succ n ih => exact .dive (.head _) ih
  cases i with
  | zero => contradiction
  | succ i =>
    intro e
    exact protectLow p h (ExtraCap.trans (sub i) (cancel ((cleanTag p).line i).1 e))

theorem take {X : Type} {le : X → X → Prop} {w : X → Nat} {xs : List X} {t : Nat}
    (leg : Legal le w t xs) (n : Nat) : Legal le w t (xs.take n) := by
  induction xs generalizing t n with
  | nil => simp [Legal]
  | cons x xs ih =>
    cases n with
    | zero => trivial
    | succ n =>
      rw [List.take_succ_cons]
      exact ⟨leg.1,fun _ k => leg.2.1 _ (List.mem_of_mem_take k),ih leg.2.2 _⟩

theorem exactPeak {A : Opening.Game} {t n : Nat} (h : n ≤ peak t A) :
    ∃ xs, TreeLegal t xs ∧ (∀ X∈xs, A X) ∧ xs.length = n := by
  obtain ⟨xs,leg,all,len⟩ := (peakSpec t A).1
  exact ⟨xs.take n,take leg n,fun _ m => all _ (List.mem_of_mem_take m),
    (List.length_take ..).trans (Nat.min_eq_left (by omega))⟩

theorem shorten {j k : Nat} {c : Raw} (paid : Paid a c k) (le : j≤k) : Paid a c j := by
  obtain ⟨ws,leg,all,len⟩ := paid
  exact ⟨ws.take j,take leg j,fun _ m => all _ (List.mem_of_mem_take m),
    (List.length_take ..).trans (Nat.min_eq_left (by omega))⟩

#print axioms warmAvoid
end TreeThree.UpperShift
