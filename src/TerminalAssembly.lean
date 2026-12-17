import ChartCore
import ControlledTriple
import NativeEndgame
import Consequences
import GlobalExchange

namespace TerminalAssembly
open TreeResearch GlobalExchange
open ControlledTriple (Triple degree below AntichainBound)
open CombReplay (tower)

noncomputable def two (x : Triple) : Tree 1 :=
  NativeBranches.real (NativeComb.tree (ChartCore.spine x.1 [x.2.1,x.2.2]))

theorem cost (x : Triple) : (two x).n=5+degree x := by
  change (NativeComb.tree _).nodes.length=_
  rw [NativeComb.sizeTree,ChartCore.spineWord]
  have h := CombReplay.wordCost x.1 [x.2.1,x.2.2]
  simp [ControlledTriple.degree,CombReplay.cost] at h ⊢; omega

theorem order (x y : Triple) : Nonempty (Embedding (two x) (two y)) ↔ below x y := by
  rw [two,two,NativeComb.nativeWords,ChartCore.spineWord,ChartCore.spineWord,←CombFrontier.greedy_exact]
  constructor
  · intro h
    obtain ⟨a,b,c,_⟩ := CombReplay.runsReflect (by simp) h
    exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    exact CombReplay.runsGraft a ⟨b,c,trivial⟩

def Represents (T : Tree 1) (x : Triple) := T.n=(two x).n ∧
  Nonempty (Embedding T (two x)) ∧ Nonempty (Embedding (two x) T)

def TwoForks (T : Tree 1) := ∃ x, Represents T x
def AtMostTwo (T : Tree 1) := TwoForks T ∨ NativeEndgame.member T

private theorem model (x : Triple) : TwoForks (two x) :=
  ⟨x,rfl,⟨NativeEndgame.idEmb _⟩,⟨NativeEndgame.idEmb _⟩⟩

private noncomputable def coords (T : Tree 1) : Triple := by
  classical exact if h : TwoForks T then h.choose else (0,0,0)

private theorem coordinate (h : TwoForks T) : Represents T (coords T) := by
  classical simpa only [coords,dif_pos h] using h.choose_spec

private theorem readHistory {xs : List (Tree 1)} {t : Nat} (h : TreeLegal t xs)
    (all : StandardTree.Permit TwoForks xs) : ControlledTriple.Play 5 t (xs.map coords) := by
  induction xs generalizing t with
  | nil => trivial
  | cons T xs ih =>
    have a := coordinate (all T (by simp))
    refine ⟨by change 5+degree (coords T)≤t; rw [←cost,←a.1]; exact h.1,?_,ih h.2.2 (fun _ ht => all _ (List.mem_cons_of_mem _ ht))⟩
    intro y hy cmp
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hy
    have b := coordinate (all U (List.mem_cons_of_mem _ hu))
    obtain ⟨f⟩ := a.2.1
    obtain ⟨g⟩ := (order _ _).mpr cmp
    obtain ⟨k⟩ := b.2.2
    exact h.2.1 U hu ⟨k.comp (g.comp f)⟩

/-- Unconditional native lower bound from an actual attainable list at every
offset, separate from the published positive-degree antichain upper bound. -/
theorem attainable (d : Nat) : ∃ xs : List (Tree 1), TreeLegal (5+d) xs ∧
    StandardTree.Permit TwoForks xs ∧ 5+d+xs.length=2+tower (d+1) := by
  obtain ⟨ys,legal,len⟩ := ControlledTriple.candidate 5 d
  refine ⟨ys.map two,TreeResearch.transfer two (fun e => (order _ _).mp e)
    (fun x => Nat.le_of_eq (cost x)) legal,?_,by simp; omega⟩
  intro U hu; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu; exact model x

theorem nextTwo (sharp : AntichainBound) (d : Nat) :
    5+d+peak (5+d) TwoForks=2+tower (d+1) := by
  obtain ⟨⟨xs,good,all,len⟩,upper⟩ := peakSpec (5+d) TwoForks
  have limit := (ControlledTriple.exactGivenAntichains sharp 5 d).2 _ (readHistory good all)
  obtain ⟨ys,ok,allowed,clock⟩ := attainable d
  have other := upper _ ok allowed
  simp only [List.length_map,len] at limit
  omega

theorem nextOne {z : Nat} (large : 2≤z) : z+peak z NativeEndgame.member=2^z := by
  obtain ⟨k,rfl⟩ : ∃ k, z=k+2 := ⟨z-2,by omega⟩
  obtain ⟨⟨xs,good,all,clock⟩,bound⟩ := NativeEndgame.exactEndgame k
  obtain ⟨⟨ys,ok,allowed,len⟩,upper⟩ := peakSpec (k+2) NativeEndgame.member
  have u := upper xs good all; have v := bound ys ok allowed
  omega

/-- The last exchange is an equality between maxima of specified native
tree families; its universal geometric proof is still owed. -/
def FinalExchange (w : Nat) :=
  peak w AtMostTwo=peak w TwoForks+peak (w+peak w TwoForks) NativeEndgame.member

theorem terminal (sharp : AntichainBound) {w : Nat} (large : 5≤w) (exchange : FinalExchange w) :
    w+peak w AtMostTwo=4*tower (w-3) := by
  obtain ⟨d,rfl⟩ : ∃ d, w=5+d := ⟨w-5,by omega⟩
  have twoClock := nextTwo sharp d
  have oneClock := nextOne (z:=5+d+peak (5+d) TwoForks) (by omega)
  rw [twoClock] at oneClock
  unfold FinalExchange at exchange
  rw [exchange,←Nat.add_assoc,twoClock,oneClock,Nat.pow_add]
  have height : 5+d-3=(d+1)+1 := by omega
  rw [height]; rfl

/-- The structural prefix hypothesis reaches the pristine native family.
Both remaining tree-game comparisons and the sharp antichain theorem are
explicit arguments, rather than a hypothesis asserting a decimal residue. -/
theorem identityFromReductions (sharp : AntichainBound) {w : Nat} (fund : tower 250≤w)
    (front : StandardTree.TREE 3+1=w+peak w AtMostTwo) (exchange : FinalExchange w) :
    Publication.Identity w := by
  have := TowerResidues.grow 250
  have eq := terminal sharp (by omega : 5≤w) exchange
  exact ⟨fund,by unfold TowerResidues.last; omega⟩

theorem decimalFromReductions (sharp : AntichainBound) {w : Nat} (fund : tower 250≤w)
    (front : StandardTree.TREE 3+1=w+peak w AtMostTwo) (exchange : FinalExchange w) :
    StandardTree.TREE 3%10=3 :=
  (Publication.fromIdentity (identityFromReductions sharp fund front exchange)).1

#print axioms decimalFromReductions
#print axioms attainable
#print axioms nextTwo
#print axioms nextOne
#print axioms terminal
#print axioms identityFromReductions
end TerminalAssembly
