import TreeThree.BinCode
import GlobalComb

/-! Replay an entire suffix after a binary noncomb using a constant
additive overhead. Only nonbinary terms require a bounded chart. -/
namespace TreeThree.BinReplay
open TreeResearch
open NativeBranches (Enters real)
open NativeComb (Mono)
open NativeAddresses (present)
open FinalLines (E comp)
open BinaryFunding (binary)
open BinaryNative (top)
open BinaryBudget (BinaryCode binaryStem binaryPair)
open NativeChartTheorem (Z form tag slots)
open NativeChartLabels (shapeCount tagEq)
open BinCode
open scoped Classical

def budget (h : Nat) := Z (6*h+10)
def K (h : Nat) := 4^(budget h+1)
def D (h : Nat) := 3*budget h
def cost (h : Nat) := 2*h + K h + 2*D h + 4

def compact (h : Nat) (T : Tree 1) := NativeCharts.size (form T) ≤ budget h

theorem smallTag {h : Nat} {T : Tree 1} (hT : compact h T) : tag T < K h :=
  NativeChartLabels.tagBound (form T) hT

theorem width {h : Nat} {T : Tree 1} (hT : compact h T) :
    (slots T).length ≤ D h := by
  unfold slots D
  rw [NativeChartLabels.width]
  exact Nat.mul_le_mul_left _ hT

noncomputable def payload (h : Nat) (T : Tree 1) :=
  NativeComb.tree (ChartCore.spine (tag T) ((K h-1-tag T)::OuterCharts.pad (D h) (slots T)))

theorem load {h : Nat} {T : Tree 1} (hT : compact h T) :
    (payload h T).nodes.length ≤ T.n + K h + 2*D h + 2 := by
  have eq := ChartCore.codeSize (OuterCharts.pad (D h) (slots T)) (smallTag hT)
  rw [OuterCharts.padWidth _ (width hT),OuterCharts.padSum] at eq
  change (payload h T).nodes.length = _ at eq
  have := NativeChartTheorem.slotCosts T
  omega

theorem read {h : Nat} {S T : Tree 1} (a : compact h S) (b : compact h T)
    (e : Enters (payload h S) (payload h T)) : E S T := by
  have dim := (OuterCharts.padWidth _ (width a)).trans (OuterCharts.padWidth _ (width b)).symm
  obtain ⟨same,fit⟩ := ChartCore.nativeChart (smallTag a) (smallTag b) dim
    ((NativeBranches.exact ..).mp e)
  have small : NativeCharts.size (form S) = NativeCharts.size (form T) := by
    rw [←shapeCount,←shapeCount,tagEq same]
  have len : (slots S).length = (slots T).length := by
    rw [slots,slots,NativeChartLabels.width,NativeChartLabels.width,small]
  exact NativeChartTheorem.compare _ _ same (OuterCharts.unpad len fit)

theorem forward (T : Tree 1) : E T (real (present T)) :=
  ⟨(NativeAddresses.isomorphism T).choose⟩

theorem back (T : Tree 1) : E (real (present T)) T := by
  obtain ⟨_,g,_⟩ := NativeAddresses.isomorphism T
  exact ⟨g⟩

theorem see {S T : Tree 1} (e : Enters (present S) (present T)) : E S T :=
  comp (forward S) (comp ((NativeBranches.exact ..).mp e) (back T))

theorem nativeBinary {S : Mono} (x : BinaryCode S) : binary (real S) :=
  (BinaryNative.binaryIff _).mpr (fun e => x ((NativeBranches.exact ..).mpr
    (BinaryNative.whole.mp e)))

theorem codeBinary {T : Tree 1} (bin : binary T) : BinaryCode (present T) := by
  intro e
  apply (BinaryNative.binaryIff _).mp bin
  exact BinaryNative.whole.mpr (comp ((NativeBranches.exact ..).mp e) (back T))

theorem combAvoid {T : Tree 1} (outside : ¬CombLevels.Full T) (a : Nat) (xs : List Nat) :
    ¬Enters (present T) (NativeComb.tree (ChartCore.spine a xs)) := by
  intro e
  have cmp : E T (CombLevels.tree ⟨a,xs⟩) :=
    comp (forward T) ((NativeBranches.exact ..).mp e)
  exact outside (OuterReserveIdeal.downward T _ cmp ⟨_,CombLevels.canonical _⟩)

noncomputable def code (p : Mono) (h : Nat) (X : Tree 1) :=
  if binary X then R p (present X) else H p (payload h X)

theorem binaryCode {p : Mono} (bin : BinaryCode p) (h : Nat) (X : Tree 1) :
    binary (real (code p h X)) := by
  apply nativeBinary
  unfold code
  split
  · exact binaryStem _ (binaryPair bin (codeBinary (by assumption)))
  · exact binaryPair (binaryPair bin bin) (OuterReserveObstruction.avoidsStar _)

theorem prepBinary {p : Mono} (bin : BinaryCode p) (x : ControlledTriple.Triple) :
    binary (real (P p (FundingTail.source x))) :=
  nativeBinary (binaryPair (binaryStem _ bin) (OuterReserveObstruction.avoidsStar _))

def ok (cut : Tree 1) (h : Nat) (X : Tree 1) :=
  ¬E cut X ∧ (¬binary X → compact h X)

theorem fee {cut X : Tree 1} {h : Nat} (fit : cut.n ≤ h) (valid : ok cut h X) :
    (real (code (present cut) h X)).n ≤ X.n + cost h := by
  change (code (present cut) h X).nodes.length ≤ _
  unfold code cost
  split
  · rw [sizeR,NativeAddresses.size,NativeAddresses.size]
    omega
  · rw [sizeH,NativeAddresses.size]
    have := load (valid.2 (by assumption))
    omega

theorem reflects {cut X Y : Tree 1} {h : Nat} (out : ¬CombLevels.Full cut)
    (vx : ok cut h X) (vy : ok cut h Y)
    (cmp : E (real (code (present cut) h X)) (real (code (present cut) h Y))) : E X Y := by
  have avoid : ¬ Enters (present cut) (present Y) := fun e => vy.1 (see e)
  have avoid' : ¬ Enters (present cut) (payload h Y) := combAvoid out _ _
  have e := (NativeBranches.exact ..).mpr cmp
  unfold code at e
  split at e <;> split at e
  · exact see (rr avoid e)
  · exact (notRH avoid' e).elim
  · exact (notHR avoid e).elim
  · exact read (vx.2 (by assumption)) (vy.2 (by assumption)) (hh avoid' e)

theorem separated {cut Y : Tree 1} {h : Nat} (out : ¬CombLevels.Full cut) (vy : ok cut h Y)
    (x : ControlledTriple.Triple) :
    ¬E (real (P (present cut) (FundingTail.source x))) (real (code (present cut) h Y)) := by
  intro cmp
  have e := (NativeBranches.exact ..).mpr cmp
  unfold code at e
  split at e
  · exact notPR (fun sub => vy.1 (see sub)) e
  · exact notPH (combAvoid out _ _) e

theorem replay {cut : Tree 1} {h t : Nat} {xs : List (Tree 1)}
    (out : ¬CombLevels.Full cut) (fit : cut.n ≤ h) (legal : TreeLegal t xs)
    (valid : ∀ X ∈ xs, ok cut h X) :
    TreeLegal (t+cost h) (xs.map (fun X => real (code (present cut) h X))) := by
  induction xs generalizing t with
  | nil => trivial
  | cons X xs ih =>
    have head := valid X (.head _)
    refine ⟨Nat.le_trans (fee fit head) (Nat.add_le_add_right legal.1 _),?_,?_⟩
    · intro T ht e
      obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp ht
      exact legal.2.1 Y hY (reflects out head (valid Y (.tail _ hY)) e)
    · rw [show t+cost h+1=t+1+cost h by omega]
      exact ih legal.2.2 (fun y hy => valid _ (.tail _ hy))

#print axioms replay
end TreeThree.BinReplay
