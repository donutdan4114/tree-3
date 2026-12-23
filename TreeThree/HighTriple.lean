import TreeThree.HighInsert
import TreeThree.HighTripleLeaf
import TreeThree.HighTripleBranch

/-! Three modifications of the existing children, before adding a
binary child, give the full binary budget six. Keep the resulting
clock symbolic. -/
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

theorem triplePatches {n : Nat} {a : Fin n → Mono}
    (big : high (real (graft 0 a))) (fit : 13 ≤ (graft 0 a).nodes.length) :
    ∃ b d c, Patch a b 3 ∧ Patch a d 3 ∧ Patch a c 2 ∧
      ¬ NativeBranches.Enters (graft 0 b) (graft 0 d) := by
  have pos : 0 < n := by
    by_contra bad
    have : n = 0 := by omega
    subst n
    rw [MarkerRank.sizeGraft] at fit
    simp at fit
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun k => (a k).nodes.length)
    ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  have max (j) : (a j).nodes.length ≤ (a i).nodes.length := h j (Finset.mem_univ _)
  by_cases large : 1 < (a i).nodes.length
  · exact tripleBranch big fit max large
  exact tripleLeaf big fit (fun j => by have := max j; have := MarkerRank.positive (a j); omega)

theorem fullRoom (s : Nat) : Cascade.close s ≤ s + peak s binary := by
  refine (LowFork.close s).trans (Nat.add_le_add_left ?_ s)
  obtain ⟨zs,g,m,l⟩ := (peakSpec s CombLevels.Full).1
  exact l.symm.le.trans ((peakSpec s binary).2 zs g
    (fun z k => BinarySplit.binaryOfFull (m z k)))

theorem tripleBlock {n : Nat} (a : Fin n → Mono) (big : high (real (graft 0 a))) {t : Nat}
    (fit : 13 ≤ (graft 0 a).nodes.length) (small : (graft 0 a).nodes.length ≤ t) :
    ∃ xs, TreeLegal (t+1) xs ∧ Cascade.close 6 ≤ xs.length+1 ∧
      ∀ z∈xs, E (real (graft 0 a)) z ∧ (graft 0 a).nodes.length < z.n := by
  obtain ⟨b,d,c,h,mid,k,avoid⟩ := triplePatches big fit
  obtain ⟨ys,ok,bin,len⟩ := (peakSpec 6 binary).1
  have bound : Cascade.close 6 ≤ 6 + ys.length := len.symm ▸ fullRoom 6
  have play : TreeLegal (t+1+1+1+1+1+1) (ys.map (extend a)) := by
    rw [show t+1+1+1+1+1+1 = 6+t by omega]
    apply DecimalExchange.additiveReplay (f:=extend a) _ _ ok
    · intro x y e
      exact BinReplay.see (cancel a ((NativeBranches.exact ..).mpr e))
    intro x; rw [extendSize]; omega
  have green {u} (m : u∈ys) : binary (real (present u)) :=
    BinReplay.nativeBinary (BinReplay.codeBinary (bin u m))
  let A := graft 0 a
  have cost : (real (unary A)).n = 1+A.nodes.length := MarkerRank.stemSize 1 _
  refine ⟨real (unary A) :: real (double a) :: real (graft 0 b) ::
      real (graft 0 d) :: real (graft 0 c) :: ys.map (extend a),
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,play⟩,by simp only [List.length_cons,List.length_map]; omega,?_⟩
  · rw [cost]; unfold A; omega
  · intro z m e
    rcases List.mem_cons.mp m with rfl|m
    · exact beforeDouble a big ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · exact h.noParent ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · exact mid.noParent ((NativeBranches.exact ..).mpr e)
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
    · exact mid.noDouble ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · exact k.noDouble ((NativeBranches.exact ..).mpr e)
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact afterDouble a big (green l) ((NativeBranches.exact ..).mpr e)
  · change (graft 0 b).nodes.length ≤ _
    rw [h.size]; omega
  · intro z m e
    rcases List.mem_cons.mp m with rfl|m
    · exact avoid ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · have le := embSize ((NativeBranches.exact ..).mpr e)
      rw [h.size,k.size] at le
      omega
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact h.reject (green l) ((NativeBranches.exact ..).mpr e)
  · change (graft 0 d).nodes.length ≤ _
    rw [mid.size]; omega
  · intro z m e
    rcases List.mem_cons.mp m with rfl|m
    · have le := embSize ((NativeBranches.exact ..).mpr e)
      rw [mid.size,k.size] at le
      omega
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact mid.reject (green l) ((NativeBranches.exact ..).mpr e)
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
  · refine ⟨(NativeBranches.exact ..).mp mid.keep,?_⟩
    change _ < (graft 0 d).nodes.length
    rw [mid.size]; omega
  rcases List.mem_cons.mp m with rfl|m
  · refine ⟨(NativeBranches.exact ..).mp k.keep,?_⟩
    change _ < (graft 0 c).nodes.length
    rw [k.size]; omega
  obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
  exact ⟨(NativeBranches.exact ..).mp (keeps a _),by rw [extendSize]; have := y.nonempty; omega⟩

theorem tripleHigh {t : Nat} (fit : 13 ≤ t) :
    Ternary.finish t + Cascade.close 6 ≤ Ternary.finish (t+1) := by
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
    obtain ⟨zs,good,gain,sub⟩ := tripleBlock a big (by omega) (s.le.trans ok.1)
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

#print axioms triplePatches
#print axioms fullRoom
#print axioms tripleBlock
#print axioms tripleHigh
end TreeThree.HighInsert
