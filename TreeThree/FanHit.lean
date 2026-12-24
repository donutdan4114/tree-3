import TreeThree.FanReplay
import TreeThree.FanHeight

/-! An unblocked family gives enough turns for a longer low replay. -/
noncomputable section
namespace TreeThree.FanCut
open TreeResearch GlobalExchange
open ProfileTrees (E)
open NativeComb (Mono leaf ident compose leafAt push)
open NativeBranches (graft real Enters constructorLaw)
open NativeAddresses (present)
open CompilerMarkers (marker pair pairKids enterChild embSize)
open MarkerRank (stem unary)
open BinSaturation (packed)
variable {n m d j k h : Nat} {S T U V : Mono} {f : Fin m → Mono}

open ControlledTriple (Triple)
open OuterReserveSaturation (Dom)
variable {s : Nat} {pre rest : List (Tree 1)} {P : Tree 1}

theorem ideal (d j : Nat) (x y : Tree 1) (e : E x y) (a : below d j y) :
    below d j x := fun h => a (compose h (RayShape.convertE.mpr e))

theorem Level.ofReal {X : Mono} (hj : 2 ≤ j) (l : Level d j X) :
    classAt d j (real X) ∧ ¬below d j (real X) :=
  ⟨⟨dive (back X) l.1, compose (dMono (by omega)) (compose l.2 (own X))⟩,
   fun a => a (compose l.2 (own X))⟩

theorem familyHit (hd : 7 ≤ d) (hj : 2 ≤ j) (le : j ≤ d)
    (large : 1000*d ≤ s) (compile : Compilation d j)
    (play : TreeLegal s (pre++P::rest))
    (all : StandardTree.Permit (classAt d j) (pre++P::rest))
    (opt : (pre++P::rest).length = peak s (classAt d j))
    (first : ∀ T∈pre, ¬below d j T) (low : below d j P)
    {F : Nat → Nat → Nat → Mono} (fam : Family d j F)
    {Q : Mono} (dom : ∀ a b c, Dom (s+pre.length) (F a b c) Q) :
    ∃ x ∈ pre, E x (real Q) := by
  by_contra no
  let h := s+pre.length
  let g (x : Triple) := real (F x.1 x.2.1 x.2.2)
  obtain ⟨xs,ok,clock⟩ := ControlledTriple.candidate (2*d+10) (h/2)
  have warm : TreeLegal h (xs.map g) := by
    apply TreeResearch.relax _ (by omega : 2*d+10+h/2 ≤ h)
    exact TreeResearch.transfer g
      (fun e => fam.reflect ((NativeBranches.exact ..).mpr e))
      (fun x => by
        have z := fam.size x.1 x.2.1 x.2.2
        simpa only [ControlledTriple.degree,Nat.add_assoc] using z) ok
  obtain ⟨prior,post,_⟩ := splitLegal (xs:=pre) (ys:=P::rest) play
  have early := DecimalExchange.join prior warm (by
    intro T ht U hu e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    apply no
    refine ⟨T,ht,BinaryNative.whole.mp ?_⟩
    exact dom x.1 x.2.1 x.2.2 (BinaryNative.top T)
      (by rw [NativeChildren.full]; exact GlobalDimension.paid prior T ht) (BinaryNative.whole.mpr e))
  have before : ∀ y ∈ pre ++ xs.map g, classAt d j y ∧ ¬below d j y := by
    intro y m
    rcases List.mem_append.mp m with u|v
    · exact ⟨all y (List.mem_append_left _ u),first y u⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp v
    exact (fam.contains ..).ofReal hj
  have code := compile h (by omega) (present P)
    (by rw [NativeAddresses.size]; exact post.1)
    (lower hj (all P (List.mem_append_right _ (.head _))) low)
  obtain ⟨ys,legal,len,stay⟩ := replay hd hj le code post.2.2 (by
    intro x a
    exact ⟨(all x (List.mem_append_right _ (.tail _ a))).1.1,
      fun e => post.2.1 x a (RayShape.convertE.mp e)⟩)
  have pay := rateRoom (h:=h) (by omega)
  have ready : rate h*(h+2) ≤ s+(pre++xs.map g).length := by
    rw [List.length_append,List.length_map]; omega
  have whole := DecimalExchange.join early (TreeResearch.relax legal ready)
    (fun x hx y hy e => (before x hx).2 (ideal d j x y e (stay y hy).2))
  have longer := (peakSpec s (classAt d j)).2 _ whole
    (List.forall_mem_append.mpr ⟨fun x i => (before x i).1, fun y i => (stay y i).1⟩)
  have r : 1 ≤ rate h := Nat.one_le_pow _ _ (by omega)
  have grow := Nat.mul_le_mul_right rest.length r
  have min := Nat.mul_le_mul_right (h+2) r
  simp only [List.length_append,List.length_cons,List.length_map,len] at longer opt
  omega

#print axioms ideal
#print axioms Level.ofReal
#print axioms familyHit
end TreeThree.FanCut
end
