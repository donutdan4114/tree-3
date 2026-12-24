import TreeThree.StarFirstBase

/-! A skew-free tree is a stem above a star, or a singleton.
A hook partition records the stem and star sizes. -/
namespace TreeThree.StarFirst
open TreeResearch NativeBranches FundingShapes EJ
open Young (Part below mass Play)
open Small (E)
open MarkedNext (SameTree)
open MultiOrder (Only)
open DModel (Obj raw)
open DPrelude (green)
open T5 (forkTop)
open Shift (Payload)
open NineCover (pos)

variable {T U : Small.Bi} {A D X Y : Bi} {u : Obj} {n m t : Nat}
  {a : Fin n → Bi} {b : Fin m → Bi} {xs : List Small.Bi}

def fan (b : Nat) := graft C (fun _ : Fin (b+1) => leaf C)
def broom (a b : Nat) := stem C a (fan b)

theorem broomSize (a b : Nat) : (broom a b).nodes.length = a+b+2 := by
  induction a with
  | zero =>
    change (fan b).nodes.length = _
    rw [fan,GoucherSize.sizeGraft]
    simp [show (leaf C).nodes.length = 1 from rfl,List.map_const',Nat.add_comm]
    omega
  | succ a ih =>
    change (unary C (broom a b)).nodes.length = _
    rw [T5.unarySize,ih]
    omega

theorem broomOrder {a b c d : Nat} (h : a ≤ c) (k : b ≤ d) :
    Enters (broom a b) (broom c d) := by
  induction h with
  | refl =>
    induction a with
    | zero =>
      exact (constructorLaw ..).mpr (.inl ⟨rfl,Fin.castLE (Nat.succ_le_succ k),
        fun _ _ e => Fin.ext (congrArg (Fin.val (n:=d+1)) e),fun _ => EChain.self _⟩)
    | succ a ih => exact mono ih
  | step _ ih => exact into ih (SevenArms.up _)

theorem broomForm (x : Obj) (g : ¬ Has (raw x)) (no : ¬ Enters skew (raw x)) :
    raw x = leaf C ∨ ∃ a b, raw x = broom a b := by
  induction x with
  | bare => exact (g (EChain.self _)).elim
  | blue => exact (g (hasRoot _)).elim
  | @one n us ih =>
    let z := fun i => raw (us i)
    have c := children (a:=z) g
    have h (i) := ih i (c i) (fun e => no (into e (rootChild (a:=z) i)))
    cases n with
    | zero =>
      exact .inl (congrArg (graft C) (show z = Fin.elim0 from funext fun i => i.elim0))
    | succ n =>
      cases n with
      | zero =>
        change graft C z = _ ∨ ∃ a b, graft C z = broom a b
        rw [singleton]
        rcases h 0 with e|⟨a,b,e⟩
        · exact .inr ⟨0,0,congrArg (unary C) e⟩
        exact .inr ⟨a+1,b,congrArg (unary C) e⟩
      | succ n =>
        refine .inr ⟨0,n+1,congrArg (graft C) (show z = (fun _ => leaf C) from ?_)⟩
        funext i
        rcases h i with e|⟨a,b,e⟩
        · exact e
        apply False.elim
        apply no (skewBelow c (by omega) i ?_)
        change 2 ≤ (raw (us i)).nodes.length
        rw [e,broomSize]
        omega

def hook (a b : Nat) : Part :=
  ⟨b+1,Fin.cases (a+1) (fun _ => 1),fun i => by
    cases i using Fin.cases with
    | zero => exact Nat.succ_pos _
    | succ => exact le_rfl⟩

def empty : Part := ⟨0,Fin.elim0,fun i => i.elim0⟩

theorem hookSize (a b : Nat) : 1 + mass (hook a b) = (broom a b).nodes.length := by
  rw [broomSize,mass,hook]
  simp only [List.finRange,List.map_ofFn,List.ofFn_succ,Function.comp_def,
    Fin.cases_zero,Fin.cases_succ,List.sum_cons,List.map_cons]
  have ones (n : Nat) : (List.ofFn (fun _ : Fin n => 1)).sum = n := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.ofFn_succ,List.sum_cons,ih,Nat.add_comm]
  rw [ones]
  omega

theorem hookOrder {a b c d : Nat} (h : below (hook a b) (hook c d)) :
    Enters (broom a b) (broom c d) := by
  obtain ⟨f,inj,le⟩ := h
  have bnd : b+1 ≤ d+1 := NativeChildren.finiteInjection f (fun _ _ h => inj h)
  have hi (i : Fin (d+1)) : (hook c d).row i ≤ c+1 := by
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ => exact Nat.succ_pos _
  have h : a+1 ≤ c+1 := (le (0 : Fin (b+1))).trans (hi _)
  exact broomOrder (by omega) (by omega)

inductive Hook : Part → Bi → Prop where
  | zero : Hook empty (leaf C)
  | pos (a b) : Hook (hook a b) (broom a b)

theorem Hook.size {p} (h : Hook p X) : 1 + mass p = X.nodes.length := by
  cases h with
  | zero => rfl
  | pos a b => exact hookSize a b

theorem Hook.order {p q} (x : Hook p X) (y : Hook q Y) (le : below p q)
    (c : ¬ Has Y) : Enters X Y := by
  cases x with
  | zero => exact DModel.green c
  | pos a b =>
    cases y with
    | zero => exact (le.choose (0 : Fin (b+1))).elim0
    | pos => exact hookOrder le

#print axioms broomForm
#print axioms Hook.order
end TreeThree.StarFirst
