import TreeThree.BinarySplit
import TreeThree.GoucherRuns

/-! Three extra vertices suffice to replay the unrestricted one-colour
game entirely within the nonbinary phase. -/
namespace TreeThree.Ternary
open TreeResearch GlobalExchange
open NativeBranches (Enters real graft constructorLaw)
open NativeComb (Mono leaf leafAt compose ident)
open NativeAddresses (present)
open BinarySplit (high v)
open GoucherRuns (weak)
open MultiOrder (W)

def arms (x : Mono) (i : Fin 3) := if i = 2 then x else leaf
def frame (x : Mono) := graft 0 (arms x)

theorem size (x : Mono) : (frame x).nodes.length = x.nodes.length + 3 := by
  rw [frame,MarkerRank.sizeGraft]
  simp [arms,List.finRange,List.ofFn_succ,show leaf.nodes.length=1 from rfl]
  omega

theorem nonbinary (x : Mono) : high (real (frame x)) := by
  intro b
  apply (BinaryNative.binaryIff _).mp b
  apply BinaryNative.whole.mpr
  apply (NativeBranches.exact ..).mp
  exact (MarkerRank.constructor 3 0 (arms x)).mpr (.inl ⟨id,fun _ _ h => h,fun _ => leafAt _⟩)

/-- Every target arm embeds in the payload. This covers a permutation
sending the source payload to a leaf, and also a dive below the root. -/
theorem reflect {x y : Mono} (e : Enters (frame x) (frame y)) : Enters x y := by
  have below (i : Fin 3) : Enters (arms y i) y := by
    unfold arms
    split
    · exact ident y
    exact leafAt y
  rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨i,dive⟩
  · exact compose (sub 2) (below (f 2))
  have enter : Enters x (frame x) := CompilerMarkers.enterChild x (arms x) 2 (ident x)
  exact compose enter (compose dive (below i))

noncomputable def code (x : Tree 1) := real (frame (present x))

theorem replay {t : Nat} {xs : List (Tree 1)} (h : TreeLegal t xs) :
    TreeLegal (t+3) (xs.map code) := by
  apply DecimalExchange.additiveReplay (f:=code) _ _ h
  · intro x y e
    exact BinReplay.see (reflect ((NativeBranches.exact ..).mpr e))
  intro x
  change (frame (present x)).nodes.length ≤ x.n + 3
  rw [size,NativeAddresses.size]

theorem floor {s : Nat} (big : 4 ≤ s) : weak (s-4) ≤ peak s high := by
  obtain ⟨xs,h,_,len⟩ := (peakSpec (s-4+1) (fun _ : Tree 1 => True)).1
  have play := replay h
  rw [show s-4+1+3=s by omega] at play
  have cap := (peakSpec s high).2 _ play (by
    intro y m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact nonbinary _)
  rw [List.length_map,len] at cap
  exact cap

theorem bound (r : Nat) : W r + weak (W r-4) ≤ v r := by
  have := MultiOrder.large r
  have := DecimalReduction.magnitude
  exact Nat.add_le_add_left (floor (by omega : 4 ≤ W r)) _

/-- First unused turn of the nonbinary phase begun at s. -/
noncomputable def finish (s : Nat) := s + peak s high

/-- Follow optimal nonbinary and binary noncomb blocks by every comb layer.
This is attainable even when s is too small for an optimality theorem. -/
theorem onward (s : Nat) :
    Cascade.close (finish s + peak (finish s) BinarySplit.low) ≤
      s + peak s (fun _ : Tree 1 => True) := by
  obtain ⟨xs,a,above,la⟩ := (peakSpec s high).1
  obtain ⟨ys,b,below,lb⟩ := (peakSpec (finish s) BinarySplit.low).1
  have front := DecimalExchange.join a (ys:=ys) (by rw [la]; exact b)
    (fun x m y k e => above x m (BinaryFunding.closed e (below y k).1))
  have non : StandardTree.Permit OuterAbsorption.Noncomb (xs++ys) := by
    intro x m
    rcases List.mem_append.mp m with m|m
    · exact fun h => above x m (BinarySplit.binaryOfFull h)
    exact (below x m).2
  let t := finish s + peak (finish s) BinarySplit.low
  have clock : s + (xs++ys).length = t := by
    rw [List.length_append,←Nat.add_assoc,la,lb]
    rfl
  obtain ⟨zs,c,_,lc⟩ := Layers.blocks 0 (Layers.top t + 1) t
  have play := DecimalExchange.join front (ys:=zs.map CombLevels.tree) (by rw [clock]; exact c)
    (by
      intro x m y k e
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp k
      exact non x m (OuterReserveIdeal.downward _ _ e ⟨z,CombLevels.canonical z⟩))
  have cap := Nat.add_le_add_left ((peakSpec s (fun _ : Tree 1 => True)).2 _
    play (fun _ _ => trivial)) s
  rw [List.length_append,List.length_map,←Nat.add_assoc,clock,lc] at cap
  exact cap

theorem step (s : Nat) (pos : 1 ≤ s) :
    3 + Cascade.close (finish s + peak (finish s) BinarySplit.low) ≤ finish (s+3) := by
  have extra := floor (s:=s+3) (by omega)
  rw [weak,show s+3-4+1 = s by omega] at extra
  have := onward s
  unfold finish at *
  omega

#print axioms floor
#print axioms bound
#print axioms step
end TreeThree.Ternary
