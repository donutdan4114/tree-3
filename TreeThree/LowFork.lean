import TreeThree.BinarySplit
import TreeThree.Cascade

/-! Four extra vertices allow every binary play, including its final
comb segment, to be replayed entirely among binary noncombs. The
common edge at the root cancels even when the two arms are exchanged. -/
namespace TreeThree.LowFork
open TreeResearch GlobalExchange
open NativeBranches (Enters real constructorLaw)
open NativeComb (Mono compose ident leaf leafAt)
open MarkerRank (unary intoStem)
open CompilerMarkers (pair pairKids pairLaw sizePair enterChild embSize)
open SortedFans (edgeTree edgeSize)
open NativeAddresses (present)
open BinaryFunding (binary)
open BinarySplit (low v)
open CombLevels (Full)
open OuterReserveObstruction (doubleEdge)
open FinalLines (E)

def fork (X : Mono) := pair edgeTree (unary X)
noncomputable def code (X : Tree 1) := real (fork (present X))

theorem size (X : Tree 1) : (code X).n = X.n + 4 := by
  change (pair edgeTree (MarkerRank.stem 1 (present X))).nodes.length = _
  rw [sizePair,edgeSize,MarkerRank.stemSize,NativeAddresses.size]
  omega

private theorem removePair {A X Y : Mono} (e : Enters (pair A X) (pair A Y)) : Enters X Y := by
  rcases (pairLaw ..).mp e with ⟨_,h⟩|⟨u,w⟩|bad|dive
  · exact h
  · exact compose w u
  · have cap := embSize bad
    rw [sizePair] at cap
    omega
  exact compose (enterChild X (pairKids A X) 1 (ident X)) dive

private theorem removeUnary {X Y : Mono} (e : Enters (unary X) (unary Y)) : Enters X Y := by
  rcases (constructorLaw ..).mp e with ⟨_,_,_,h⟩|⟨_,dive⟩
  · exact h 0
  exact compose (intoStem 1 X) dive

theorem reflect {X Y : Tree 1} (e : E (code X) (code Y)) : E X Y :=
  BinReplay.see (removeUnary (removePair ((NativeBranches.exact ..).mpr e)))

theorem double (X : Mono) : Enters doubleEdge (fork X) := by
  apply (pairLaw ..).mpr
  refine .inl ⟨ident _,?_⟩
  exact (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ h => h,fun _ => leafAt _⟩)

theorem inside {X : Tree 1} (b : binary X) : low (code X) := by
  constructor
  · exact BinReplay.nativeBinary (BinaryBudget.binaryPair
      (BinaryBudget.binaryStem 1 BinaryBudget.binaryLeaf)
      (BinaryBudget.binaryStem 1 (BinReplay.codeBinary b)))
  intro h
  exact (OuterReserveObstruction.fullClean h).2
    (BinaryNative.whole.mpr ((NativeBranches.exact ..).mp (double (present X))))

theorem replay {s : Nat} {xs : List (Tree 1)} (ok : TreeLegal s xs) :
    TreeLegal (s+4) (xs.map code) := by
  induction xs generalizing s with
  | nil => trivial
  | cons X xs ih =>
    refine ⟨?_,?_,ih ok.2.2⟩
    · rw [size]
      exact Nat.add_le_add_right ok.1 _
    intro Y m e
    obtain ⟨Z,h,rfl⟩ := List.mem_map.mp m
    exact ok.2.1 Z h (reflect e)

theorem lift (s : Nat) : peak s binary ≤ peak (s+4) low := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec s binary).1
  have cap := (peakSpec (s+4) low).2 _ (replay ok) (by
    intro X h
    obtain ⟨Y,m,rfl⟩ := List.mem_map.mp h
    exact inside (all Y m))
  rwa [List.length_map,len] at cap

noncomputable def finish (s : Nat) := s + peak s low

theorem atV (r : Nat) : finish (v r) = TREEn.u r := (BinarySplit.endpoint r).symm

theorem append (s : Nat) :
    peak s low + peak (finish s) Full ≤ peak s binary := by
  obtain ⟨xs,ok,all,len⟩ := (peakSpec s low).1
  obtain ⟨ys,leg,allow,sz⟩ := (peakSpec (finish s) Full).1
  have post : TreeLegal (s+xs.length) ys := by rw [len]; exact leg
  have joined := DecimalExchange.join ok post
    (fun S h T m cmp => (all _ h).2 (OuterReserveIdeal.downward _ _ cmp (allow _ m)))
  have cap := (peakSpec s binary).2 _ joined (by
    intro T m
    rcases List.mem_append.mp m with h|h
    · exact (all T h).1
    exact BinarySplit.binaryOfFull (allow T h))
  rwa [List.length_append,len,sz] at cap

theorem close (t : Nat) : Cascade.close t ≤ t + peak t Full := by
  obtain ⟨xs,ok,_,len⟩ := Layers.blocks 0 (Layers.top t + 1) t
  have le := (peakSpec t Full).2 _ ok (by
    intro T m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact ⟨x,CombLevels.canonical x⟩)
  rw [List.length_map] at le
  exact len.symm.le.trans (Nat.add_le_add_left le t)

theorem step (s : Nat) : 4 + Cascade.close (finish s) ≤ finish (s+4) := by
  have cap := (append s).trans (lift s)
  have len := close (finish s)
  unfold finish at *
  omega

#print axioms lift
#print axioms step
#print axioms atV
end TreeThree.LowFork
