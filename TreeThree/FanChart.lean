import TreeThree.BinReplay
import TreeThree.RayCode

/-! Degree and branching depth suffice for the existing additive comb chart.
The height counts only jumps to exceptional children, so a forbidden dense
comb controls it even with arbitrarily long unary chains. -/
noncomputable section
namespace TreeThree.FanChart
open TreeResearch StandardTree NativeChildren BinarySpine
open NativeCharts ChartBranches NativeChartExtraction
open NativeChartBounds (Degree dense capacity denseIn)
open NativeBranches (real)
open NativeAddresses (present)
open NativeChartTheorem (tag slots)
open BinaryNative (top)
open ProfileTrees (E)
open RayShape (tip bush)
open CombLevels (Word tree)
variable {d h : Nat} {S T : Tree 1}

private theorem star (p : TreePoint) (many : d ≤ (branches p).length) :
    Below (top (bush d)) p := by
  let pick (i : Fin d) := (branches p).get (Fin.castLE many i)
  apply NativeGraft.assign (ks:=fun _ : Fin d => present tip) (Subsingleton.elim _ _) pick
  · intro i j eq
    exact Fin.ext (congrArg (Fin.val (n:=(branches p).length)) (getInj (branchesNodup p) eq))
  · intro i
    have e := ProfileTrees.law.trans (RayShape.back tip) (RayShape.tipIn (real NativeComb.leaf))
    exact NativeGraft.comp (BinaryNative.whole.mpr e) (leafIn _)

theorem degree (p : TreePoint) (miss : ¬ Below (top (bush (d+1))) p) :
    Degree d (describe p) := by
  have step (i : Branch p) : Degree d (describe (pointAt p i)) :=
    degree (pointAt p i) (fun e => miss (NativeGraft.comp e (region p _ i.property.1)))
  rw [describe]
  split
  · rename_i i _
    have eq (f : Form) : Degree d (raise f) ↔ Degree d f := by
      cases f
      simp only [Degree,raise]
    exact (eq _).mpr (step i)
  · rw [Degree]
    constructor
    · rw [List.length_map]
      have le : (branches p).length ≤ d := Nat.le_of_not_gt (fun e => miss (star p e))
      have := orderLen p
      omega
    · intro f m
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
      exact step i
termination_by mass p
decreasing_by apply smaller

theorem compact (hd : d ≤ h) (deg : ¬ E (bush (d+1)) T)
    (short : ¬ E (real (dense (6*h+5))) T) : BinReplay.compact h T := by
  have a := degree (d:=d) (top T) (fun e => deg (BinaryNative.whole.mp e))
  have b : height (describe (top T)) ≤ 6*h+5 :=
    Nat.le_of_not_gt (fun e => short (BinaryNative.whole.mp (denseIn _ _ e)))
  apply (capacity _ a b).trans
  unfold BinReplay.budget NativeChartTheorem.Z
  exact (Nat.pow_le_pow_left (by omega : d+1 ≤ 2*(6*h+10)+1) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

def word (h : Nat) (T : Tree 1) : Word :=
  ⟨tag T,(BinReplay.K h-1-tag T)::OuterCharts.pad (BinReplay.D h) (slots T)⟩

theorem load (c : BinReplay.compact h T) :
    (tree (word h T)).n ≤ T.n + BinReplay.K h + 2*BinReplay.D h + 2 :=
  BinReplay.load c

theorem read (a : BinReplay.compact h S) (b : BinReplay.compact h T)
    (e : E (tree (word h S)) (tree (word h T))) : E S T :=
  BinReplay.read a b ((NativeBranches.exact ..).mpr e)

theorem paid (large : 4096 ≤ h) : h+1+BinReplay.cost h < SortedSupply.E 12 h := by
  have grow := OuterReserveBudget.baseLE 6 h
  have ample := OuterReserveBudget.expLinear
    (show 4096 ≤ SortedSupply.E 6 h by omega)
  have lift : 6*h+10 ≤ SortedSupply.E 7 h := by
    rw [show 7=6+1 by decide,SortedSupply.expStep]
    omega
  have more : SortedSupply.E 4 (6*h+10) ≤ SortedSupply.E 11 h :=
    SortedSupply.monoE lift 4
  obtain ⟨a,b⟩ := NativeChartTheorem.budget (v:=6*h+10) (by omega)
  have c : BinReplay.K h ≤ SortedSupply.E 11 h := a.trans more
  have d : BinReplay.D h ≤ SortedSupply.E 11 h := b.trans more
  have e := OuterReserveBudget.baseLE 11 h
  have f := OuterReserveBudget.expLinear (show 4096 ≤ SortedSupply.E 11 h by omega)
  rw [show 12=11+1 by decide,SortedSupply.expStep]
  unfold BinReplay.cost
  omega

#print axioms degree
#print axioms compact
#print axioms load
#print axioms read
#print axioms paid
end TreeThree.FanChart
end
