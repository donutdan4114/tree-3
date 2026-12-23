import TreeThree.HighTriple

/-! Restore a single leaf immediately before each of the last two
modifications. At fixed root degree a new target leaf cannot create
a comparison. A match into it can be sent to the unused old child. -/
namespace TreeThree.HighInsert
open TreeResearch GlobalExchange
open NativeComb (Mono leaf compose leafAt)
open NativeBranches (real graft Enters constructorLaw)
open CompilerMarkers (embSize enterChild)
open BinaryFunding (binary)
open BinarySplit (high)
open FinalLines (E comp)
open NativeAddresses (present)
open MarkerRank (unary intoStem)
open ExtraCap.Gain

variable {n : Nat} {a b : Fin n → Mono} {k : Nat}

theorem discardLeaf (e : Enters (graft 0 a) (extra b leaf)) : Enters (graft 0 a) (graft 0 b) := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨j,dive⟩
  · obtain ⟨k,no⟩ : ∃ k, ∀ i, f i ≠ k := by
      by_contra! bad
      choose g rev using bad
      apply Nat.not_succ_le_self n
      exact NativeChildren.finiteInjection g (fun i j eq =>
        (rev i).symm.trans ((congrArg f eq).trans (rev j)))
    let g := Equiv.swap 0 k
    have moved (i) : ∃ j : Fin n, g (f i) = j.succ := by
      cases eq : g (f i) using Fin.cases with
      | zero =>
        have fixed : g k = 0 := Equiv.swap_apply_right _ _
        exact (no i (g.injective (eq.trans fixed.symm))).elim
      | succ j => exact ⟨j,rfl⟩
    refine (constructorLaw ..).mpr (.inl ⟨rfl,fun i => (moved i).choose,?_,?_⟩)
    · intro i j eq
      exact inj i j (g.injective ((moved i).choose_spec.trans
        ((congrArg Fin.succ eq).trans (moved j).choose_spec.symm)))
    intro i
    have t := sub i
    by_cases eq : f i = 0
    · rw [eq] at t
      exact compose t (leafAt _)
    have back : f i = (moved i).choose.succ := by
      simpa only [g,Equiv.swap_apply_of_ne_of_ne eq (no i)] using (moved i).choose_spec
    rw [back] at t
    exact t
  cases j using Fin.cases with
  | zero => exact compose dive (leafAt _)
  | succ j => exact enterChild _ b j dive

theorem Patch.noLeaf (h : Patch a b k) (fit : 13 ≤ (graft 0 a).nodes.length)
    (j : Fin (n+1)) : ¬ Enters (graft 0 a) (put b leaf j) := by
  cases j using Fin.cases with
  | zero =>
    intro e
    have : (graft 0 a).nodes.length ≤ 1 := embSize e
    omega
  | succ j => exact h.avoid j

theorem Patch.noParentLeaf (h : Patch a b k) (fit : 13 ≤ (graft 0 a).nodes.length) :
    ¬ Enters (unary (graft 0 a)) (extra b leaf) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨j,dive⟩
  · exact h.noLeaf fit (f 0) (sub 0)
  exact h.noLeaf fit j (compose (intoStem 1 _) dive)

theorem Patch.noDoubleLeaf (h : Patch a b k) (fit : 13 ≤ (graft 0 a).nodes.length) :
    ¬ Enters (double a) (extra b leaf) := by
  intro e
  obtain ⟨j,dive⟩ := NativeBranches.forcedDive _ _ _ _ (show n+1 < n+2 by omega) e
  exact h.noLeaf fit j (compose (keepDouble a) dive)

theorem noBack (b : Fin n → Mono) : ¬ Enters (extra b leaf) (graft 0 b) := by
  intro e
  have sz := embSize e
  rw [size] at sz
  have : leaf.nodes.length = 1 := rfl
  omega

theorem Patch.pay (h : Patch a b k) :
    (extra b leaf).nodes.length = (graft 0 a).nodes.length + k + 1 := by
  rw [ExtraCap.Gain.size,h.size]
  rfl

theorem extraBlock {n : Nat} (a : Fin n → Mono) (big : high (real (graft 0 a))) {t : Nat}
    (fit : 13 ≤ (graft 0 a).nodes.length) (small : (graft 0 a).nodes.length ≤ t) :
    ∃ xs, TreeLegal (t+1) xs ∧ Cascade.close 8 ≤ xs.length+1 ∧
      ∀ z∈xs, E (real (graft 0 a)) z ∧ (graft 0 a).nodes.length < z.n := by
  obtain ⟨b,d,c,h,mid,k,avoid⟩ := triplePatches big fit
  obtain ⟨ys,ok,bin,len⟩ := (peakSpec 8 binary).1
  have bound : Cascade.close 8 ≤ 8 + ys.length := len.symm ▸ fullRoom 8
  have play : TreeLegal (t+1+1+1+1+1+1+1+1) (ys.map (extend a)) := by
    rw [show t+1+1+1+1+1+1+1+1 = 8+t by omega]
    apply DecimalExchange.additiveReplay (f:=extend a) _ _ ok
    · intro x y e
      exact BinReplay.see (cancel a ((NativeBranches.exact ..).mpr e))
    intro x; rw [extendSize]; omega
  have green {u} (m : u∈ys) : binary (real (present u)) :=
    BinReplay.nativeBinary (BinReplay.codeBinary (bin u m))
  let A := graft 0 a
  have cost : (real (unary A)).n = 1+A.nodes.length := MarkerRank.stemSize 1 _
  have diff {u : Fin n → Mono} (g : Patch a u 3) :
      ¬ Enters (graft 0 u) (graft 0 c) := by
    intro e
    have le := embSize e
    rw [g.size,k.size] at le
    omega
  refine ⟨real (unary A) :: real (double a) :: real (graft 0 b) ::
      real (extra d leaf) :: real (graft 0 d) :: real (extra c leaf) :: real (graft 0 c) :: ys.map (extend a),
    ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,play⟩,by simp only [List.length_cons,List.length_map]; omega,?_⟩
  · rw [cost]; unfold A; omega
  · intro z m e
    rcases List.mem_cons.mp m with rfl|m
    · exact beforeDouble a big ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · exact h.noParent ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · exact mid.noParentLeaf fit ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · exact mid.noParent ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · exact k.noParentLeaf fit ((NativeBranches.exact ..).mpr e)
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
    · exact mid.noDoubleLeaf fit ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · exact mid.noDouble ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · exact k.noDoubleLeaf fit ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · exact k.noDouble ((NativeBranches.exact ..).mpr e)
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact afterDouble a big (green l) ((NativeBranches.exact ..).mpr e)
  · change (graft 0 b).nodes.length ≤ _
    rw [h.size]; omega
  · intro z m e
    rcases List.mem_cons.mp m with rfl|m
    · exact avoid (discardLeaf ((NativeBranches.exact ..).mpr e))
    rcases List.mem_cons.mp m with rfl|m
    · exact avoid ((NativeBranches.exact ..).mpr e)
    rcases List.mem_cons.mp m with rfl|m
    · exact diff h (discardLeaf ((NativeBranches.exact ..).mpr e))
    rcases List.mem_cons.mp m with rfl|m
    · exact diff h ((NativeBranches.exact ..).mpr e)
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact h.reject (green l) ((NativeBranches.exact ..).mpr e)
  · change (extra d leaf).nodes.length ≤ _
    rw [mid.pay]; omega
  · intro z m e
    rcases List.mem_cons.mp m with rfl|m
    · exact noBack d ((NativeBranches.exact ..).mpr e)
    have sub : E (real (graft 0 d)) z := comp ((NativeBranches.exact ..).mp (keeps d leaf)) e
    rcases List.mem_cons.mp m with rfl|m
    · exact diff mid (discardLeaf ((NativeBranches.exact ..).mpr sub))
    rcases List.mem_cons.mp m with rfl|m
    · exact diff mid ((NativeBranches.exact ..).mpr sub)
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact mid.reject (green l) ((NativeBranches.exact ..).mpr sub)
  · change (graft 0 d).nodes.length ≤ _
    rw [mid.size]; omega
  · intro z m e
    rcases List.mem_cons.mp m with rfl|m
    · exact diff mid (discardLeaf ((NativeBranches.exact ..).mpr e))
    rcases List.mem_cons.mp m with rfl|m
    · exact diff mid ((NativeBranches.exact ..).mpr e)
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact mid.reject (green l) ((NativeBranches.exact ..).mpr e)
  · change (extra c leaf).nodes.length ≤ _
    rw [k.pay]; omega
  · intro z m e
    rcases List.mem_cons.mp m with rfl|m
    · exact noBack c ((NativeBranches.exact ..).mpr e)
    obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
    exact k.reject (green l) (compose (keeps c leaf) ((NativeBranches.exact ..).mpr e))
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
  · refine ⟨(NativeBranches.exact ..).mp (compose mid.keep (keeps d leaf)),?_⟩
    change _ < (extra d leaf).nodes.length
    rw [mid.pay]; omega
  rcases List.mem_cons.mp m with rfl|m
  · refine ⟨(NativeBranches.exact ..).mp mid.keep,?_⟩
    change _ < (graft 0 d).nodes.length
    rw [mid.size]; omega
  rcases List.mem_cons.mp m with rfl|m
  · refine ⟨(NativeBranches.exact ..).mp (compose k.keep (keeps c leaf)),?_⟩
    change _ < (extra c leaf).nodes.length
    rw [k.pay]; omega
  rcases List.mem_cons.mp m with rfl|m
  · refine ⟨(NativeBranches.exact ..).mp k.keep,?_⟩
    change _ < (graft 0 c).nodes.length
    rw [k.size]; omega
  obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
  exact ⟨(NativeBranches.exact ..).mp (keeps a _),by rw [extendSize]; have := y.nonempty; omega⟩

theorem extraHigh {t : Nat} (fit : 13 ≤ t) :
    Ternary.finish t + Cascade.close 8 ≤ Ternary.finish (t+1) := by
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
    obtain ⟨zs,good,gain,sub⟩ := extraBlock a big (by omega) (s.le.trans ok.1)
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

#print axioms discardLeaf
#print axioms extraBlock
#print axioms extraHigh
end TreeThree.HighInsert
