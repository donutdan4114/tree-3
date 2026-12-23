import TreeThree.HighInsertPatch

/-! One spare turn for a nonbinary tree now finances four initial
extensions, followed by the complete binary game with allowance five. -/
namespace TreeThree.HighInsert
open TreeResearch GlobalExchange
open NativeComb (Mono leaf)
open NativeBranches (real graft)
open CompilerMarkers (embSize)
open BinaryFunding (binary)
open BinarySplit (high)
open FinalLines (E comp)
open NativeAddresses (present)
open MarkerRank (unary intoStem)
open ExtraCap.Gain

theorem binaryRoom : 59 ≤ peak 5 binary := by
  have h := (LowFork.close 5).trans (Nat.add_le_add_left
    (show peak 5 CombLevels.Full ≤ peak 5 binary from by
      obtain ⟨zs,g,m,l⟩ := (peakSpec 5 CombLevels.Full).1
      exact l.symm.le.trans ((peakSpec 5 binary).2 zs g
        (fun z k => BinarySplit.binaryOfFull (m z k)))) 5)
  have eq : Cascade.close 5 = 64 := by decide +kernel
  omega

theorem highBlock {n : Nat} (a : Fin n → Mono) (big : high (real (graft 0 a))) {t : Nat}
    (fit : 5 ≤ (graft 0 a).nodes.length) (small : (graft 0 a).nodes.length ≤ t) :
    ∃ xs, TreeLegal (t+1) xs ∧ 63 ≤ xs.length ∧
      ∀ z∈xs, E (real (graft 0 a)) z ∧ (graft 0 a).nodes.length < z.n := by
  obtain ⟨b,c,h,k⟩ := patches big fit
  obtain ⟨ys,ok,bin,len⟩ := (peakSpec 5 binary).1
  have bound : 59 ≤ ys.length := len.symm ▸ binaryRoom
  have play : TreeLegal (t+1+1+1+1+1) (ys.map (extend a)) := by
    rw [show t+1+1+1+1+1 = 5+t by omega]
    apply DecimalExchange.additiveReplay (f:=extend a) _ _ ok
    · intro x y e
      exact BinReplay.see (cancel a ((NativeBranches.exact ..).mpr e))
    intro x; rw [extendSize]; omega
  have green {u} (m : u∈ys) : binary (real (present u)) :=
    BinReplay.nativeBinary (BinReplay.codeBinary (bin u m))
  let A := graft 0 a
  have cost : (real (unary A)).n = 1+A.nodes.length := MarkerRank.stemSize 1 _
  refine ⟨real (unary A) :: real (double a) :: real (graft 0 b) ::
      real (graft 0 c) :: ys.map (extend a),
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,play⟩,by simp; omega,?_⟩
  · rw [cost]; unfold A; omega
  · intro z m e
    rcases List.mem_cons.mp m with rfl|m
    · exact beforeDouble a big ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · exact h.noParent ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · exact k.noParent ((NativeBranches.exact ..).mpr e)
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact ancestor a big (green l) ((NativeBranches.exact ..).mpr e)
  · change (double a).nodes.length ≤ _
    rw [doubleSize]; omega
  · intro z m e
    rcases List.mem_cons.mp m with rfl|m
    · exact h.noDouble ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · exact k.noDouble ((NativeBranches.exact ..).mpr e)
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact afterDouble a big (green l) ((NativeBranches.exact ..).mpr e)
  · change (graft 0 b).nodes.length ≤ _
    rw [h.size]; omega
  · intro z m e
    rcases List.mem_cons.mp m with rfl|m
    · have d := embSize ((NativeBranches.exact ..).mpr e)
      rw [h.size,k.size] at d
      omega
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact h.reject (green l) ((NativeBranches.exact ..).mpr e)
  · change (graft 0 c).nodes.length ≤ _
    rw [k.size]; omega
  · intro z m e
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact k.reject (green l) ((NativeBranches.exact ..).mpr e)
  intro z m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨(NativeBranches.exact ..).mp (intoStem 1 _),by rw [cost]; unfold A; omega⟩
  rcases List.mem_cons.mp m with rfl|m
  · refine ⟨(NativeBranches.exact ..).mp (keepDouble a),?_⟩
    change _ < (double a).nodes.length
    rw [doubleSize]; omega
  rcases List.mem_cons.mp m with rfl|m
  · refine ⟨(NativeBranches.exact ..).mp h.keep,?_⟩
    change _ < (graft 0 b).nodes.length
    rw [h.size]; omega
  rcases List.mem_cons.mp m with rfl|m
  · refine ⟨(NativeBranches.exact ..).mp k.keep,?_⟩
    change _ < (graft 0 c).nodes.length
    rw [k.size]; omega
  obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
  exact ⟨(NativeBranches.exact ..).mp (keeps a _),by rw [extendSize]; have := y.nonempty; omega⟩

theorem saturated {t : Nat} {X : Tree 1} {xs : List (Tree 1)}
    (ok : TreeLegal t (X::xs)) (big : high X) (adm : ∀ y∈xs, high y)
    (len : (X::xs).length = peak t high) : X.n = t := by
  apply Nat.le_antisymm ok.1
  by_contra no
  let y := real (unary (present X))
  have keep : E X y := comp (BinReplay.forward X) ((NativeBranches.exact ..).mp (intoStem 1 _))
  have sz : y.n = 1 + X.n := (MarkerRank.stemSize 1 (present X)).trans (by rw [NativeAddresses.size])
  have play : TreeLegal t (y::X::xs) := by
    refine ⟨by omega,?_,relax ok (by omega)⟩
    intro z m e
    rcases List.mem_cons.mp m with rfl|m
    · have := ProfileTrees.mono e
      omega
    exact ok.2.1 _ m (comp keep e)
  have cap := (peakSpec t high).2 _ play (List.forall_mem_cons.mpr
    ⟨fun b => big (BinaryFunding.closed keep b),List.forall_mem_cons.mpr ⟨big,adm⟩⟩)
  rw [List.length_cons,len] at cap
  omega

theorem moreHigh {t : Nat} (fit : 5 ≤ t) :
    Ternary.finish t + 64 ≤ Ternary.finish (t+1) := by
  obtain ⟨xs,ok,adm,len⟩ := (peakSpec t high).1
  cases xs with
  | nil =>
    have p : TreeLegal t [real (Ternary.frame leaf)] :=
      ⟨show 4 ≤ t by omega,by simp,trivial⟩
    have h := (peakSpec t high).2 _ p (List.forall_mem_cons.mpr ⟨Ternary.nonbinary _,by simp⟩)
    rw [←len] at h
    contradiction
  | cons X xs =>
    obtain ⟨n,a,forward,back⟩ := unpack X
    have s : (graft 0 a).nodes.length = X.n :=
      Nat.le_antisymm (ProfileTrees.mono back) (ProfileTrees.mono forward)
    have big : high (real (graft 0 a)) := fun h => adm X (.head _) (BinaryFunding.closed forward h)
    have eq := saturated ok (adm X (.head _)) (fun z m => adm z (.tail _ m)) len
    obtain ⟨zs,good,gain,sub⟩ := highBlock a big (by omega) (s.le.trans ok.1)
    have play := DecimalExchange.join good (ys:=X::xs) (relax ok (by omega)) (by
      intro z m u k e
      rcases List.mem_cons.mp k with rfl|k
      · have := (sub z m).2
        have := ProfileTrees.mono e
        omega
      exact ok.2.1 _ k (comp (comp forward (sub _ m).1) e))
    have cap := (peakSpec (t+1) high).2 _ play (by
      intro z m
      rcases List.mem_append.mp m with m|m
      · exact fun h => big (BinaryFunding.closed (sub z m).1 h)
      exact adm _ m)
    unfold Ternary.finish
    rw [List.length_append,len] at cap
    omega

#print axioms binaryRoom
#print axioms highBlock
#print axioms saturated
#print axioms moreHigh
end TreeThree.HighInsert
