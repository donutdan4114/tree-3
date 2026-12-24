import TreeThree.InsideDepth

noncomputable section
namespace TreeThree.InsideDepth
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (node project align tip tipIn chain bush up upIn upSize edge)
open GuardPair (fork forkSize)
open StarWarm (B J graft arms leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open MiddleSingle (Large)
open StrictSeeds (spike form)
open CombLevels (Word tree)
variable {n d : Nat} {T V W U X Y : Tree 1} {x y : Trio}

open TrioNext (Opt)
open MiddleCut (Pairs)
open MiddleSingle (Single line lineCost lineOK)
open MarkedCut (mid)
variable {i r : Nat} {xs : List Trio}

inductive Full (d : Nat) : Nat → Tree 1 → Prop
  | base {f : Fin d → Tree 1} (a : ∀ i, (f i).n = 3) : Full d 0 (node f)
  | step {j : Nat} {f : Fin d → Tree 1} (a : ∀ i, Full d j (f i)) : Full d (j+1) (node f)

theorem Full.cost (h : Full d i T) : T.n = witness d i := by
  induction h with
  | base a => simp [RayShape.total,a,witness,mul_comm,add_comm]
  | step a ih => simp [RayShape.total,ih,witness]

theorem Full.middle (hn : 5 ≤ n) (h : Full (n+2) i T) : mid (n+1) T := by
  induction h with
  | @base f a =>
    constructor
    · apply align id (Function.injective_id)
      intro j
      cases j using Fin.cases with
      | zero => exact edge (by rw [a]; decide)
      | succ j => exact tipIn _
    intro e
    obtain ⟨j,l⟩ := Inside.down (by omega) e
    exact StarWarm.smallNo (by rw [a]; omega) l
  | @step j f a ih =>
    refine ⟨ProfileTrees.law.trans (ih 0).1 (RayShape.child f 0),?_⟩
    intro e
    obtain ⟨k,l⟩ := Inside.down (by omega) e
    exact (ih k).2 l

theorem Full.existsTree (d i : Nat) : ∃ T, Full d i T := by
  induction i with
  | zero => exact ⟨_,.base (f:=fun _ => chain 2) (by simp)⟩
  | succ i ih =>
    obtain ⟨T,a⟩ := ih
    exact ⟨_,.step (f:=fun _ => T) (fun _ => a)⟩

theorem witnessMono (hd : 2 ≤ d) : Monotone (witness d) := by
  refine monotone_nat_of_le_succ (fun k => ?_)
  have a := Nat.mul_le_mul_right (witness d k) (by omega : 1 ≤ d)
  rw [witness]
  omega

theorem contains (eq : n+1 = leaves-1) (lo : 2 ≤ r)
    (opt : Opt (3*(n+4)+r) (Pairs (n+1)) xs) :
    ∃ pre tail, xs = pre++tail ∧ Opt (3*(n+4)+r) (Large (n+1)) pre ∧
      Opt (3*(n+4)+r+pre.length) (Single (n+1)) tail ∧
      ∀ i ≤ 20*Trio.initial, ∀ T, Full (n+2) i T →
        Profile.Present Match tail (line (n+1) T) := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  obtain ⟨pre,tail,a,p,q⟩ := PairStart.split eq (by omega) opt
  refine ⟨pre,tail,a,p,q,?_⟩
  have long := enough hn lo (s:=pre.length) ⟨⟨pre,p.1,p.2.1,rfl⟩,p.2.2⟩
  have b := fits (d:=n+2) (t:=Trio.initial) (by omega)
    (by unfold leaves at eq; norm_num; omega) (by decide)
  intro i le T h
  have c := witnessMono (by omega : 2 ≤ n+2) le
  apply q.maxed.initial TrioNext.law (lineOK (by omega) (h.middle hn))
  rw [lineCost,h.cost]
  omega

#print axioms Full.cost
#print axioms Full.middle
#print axioms Full.existsTree
#print axioms witnessMono
#print axioms contains
end TreeThree.InsideDepth
end
