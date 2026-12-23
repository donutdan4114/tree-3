import TreeThree.ExtraCapBound

/-! Spending an extra unit of allowance at the first nonbinary tree.
Insert an ancestor, two leaves at the root, and then one arbitrary
binary branch at the root. -/
namespace TreeThree.ExtraCap.Gain
open TreeResearch GlobalExchange
open NativeComb (Mono leaf compose ident)
open NativeBranches (Enters real graft constructorLaw)
open CompilerMarkers (embSize enterChild)
open BinaryFunding (binary)
open BinarySplit (high low)
open FinalLines (E comp)
open NativeAddresses (present)
open MarkerRank (unary intoStem)
open NativeChartExtraction (graftIso describes Iso listGraft)
open StandardTree NativeChildren BinaryNative

theorem unpack (X : Tree 1) :
    ∃ n, ∃ a : Fin n → Mono, E X (real (graft 0 a)) ∧ E (real (graft 0 a)) X := by
  let p := BinaryNative.top X
  let ks := (branches p).map (fun i => NativeCharts.build (NativeChartExtraction.describe (pointAt p i)))
  have h : Iso p (BinaryNative.top (real (listGraft ks))) := by
    apply graftIso p (branches p) ks (List.length_map _) (branchesNodup _) (inBranches _)
    intro i
    simp only [ks,List.get_eq_getElem,List.getElem_map]
    exact (describes _).1
  exact ⟨_,_,whole.mp h.1,whole.mp h.2⟩

variable {n : Nat} (a : Fin n → Mono)

def put (x : Mono) (i : Fin (n+1)) : Mono := Fin.cases x a i
def extra (x : Mono) := graft 0 (put a x)
def double := extra (put a leaf) leaf

theorem size (x : Mono) :
    (extra a x).nodes.length = (graft 0 a).nodes.length + x.nodes.length := by
  rw [extra,MarkerRank.sizeGraft,MarkerRank.sizeGraft]
  simp [put,List.finRange,List.map_ofFn,List.ofFn_succ,Function.comp_def]
  omega

theorem doubleSize :
    (double a).nodes.length = (graft 0 a).nodes.length + 2 := by
  rw [double,size]
  change (extra a leaf).nodes.length + 1 = _
  rw [size]
  rfl

theorem keeps (x : Mono) : Enters (graft 0 a) (extra a x) := by
  apply (constructorLaw ..).mpr
  exact .inl ⟨rfl,Fin.succ,fun _ _ h => Fin.succ_inj.mp h,fun i => ident _⟩

theorem keepDouble : Enters (graft 0 a) (double a) :=
  compose (keeps a leaf) (keeps (put a leaf) leaf)

theorem smaller (i : Fin n) : (a i).nodes.length < (graft 0 a).nodes.length := by
  rw [MarkerRank.sizeGraft]
  have h : (a i).nodes.length ≤ ((List.finRange n).map (fun j => (a j).nodes.length)).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  omega


theorem noChild {x : Mono} (big : high (real (graft 0 a))) (bin : binary (real x))
    (i : Fin (n+1)) : ¬ Enters (graft 0 a) (put a x i) := by
  intro e
  cases i using Fin.cases with
  | zero => exact big (BinaryFunding.closed ((NativeBranches.exact ..).mp e) bin)
  | succ i => exact Nat.not_le_of_gt (smaller a i) (embSize e)

theorem cancel {x y : Mono} (e : Enters (extra a x) (extra a y)) :
    Enters x y := by
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨i,dive⟩
  · by_contra no
    let P (i : Fin (n+1)) := Enters x (put a x i)
    have keep (i) (h : P i) : f i ≠ 0 ∧ P (f i) := by
      have k := compose h (sub i)
      cases eq : f i using Fin.cases with
      | zero => rw [eq] at k; exact (no k).elim
      | succ j => rw [eq] at k; exact ⟨Fin.succ_ne_zero _,k⟩
    let g : Subtype P → Subtype P := fun i => ⟨f i.val,(keep i.val i.property).2⟩
    have mono : Function.Injective g :=
      fun i j eq => Subtype.ext (inj _ _ (congrArg Subtype.val eq))
    obtain ⟨i,eq⟩ := Finite.surjective_of_injective mono ⟨0,ident _⟩
    exact (keep i.val i.property).1 (congrArg Subtype.val eq)
  · cases i using Fin.cases with
    | zero => exact compose (enterChild x (put a x) 0 (ident _)) dive
    | succ i => exact (Nat.not_le_of_gt (smaller a i) (embSize (compose (keeps a x) dive))).elim

theorem ancestor {x : Mono} (big : high (real (graft 0 a))) (bin : binary (real x)) :
    ¬ Enters (MarkerRank.unary (graft 0 a)) (extra a x) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨i,d⟩
  · exact noChild a big bin (f 0) (sub 0)
  exact noChild a big bin i (compose (intoStem 1 _) d)

theorem beforeDouble (big : high (real (graft 0 a))) :
    ¬ Enters (MarkerRank.unary (graft 0 a)) (double a) := by
  have no (i) : ¬ Enters (graft 0 a) (put (put a leaf) leaf i) := by
    cases i using Fin.cases with
    | zero => exact fun e => big (BinaryFunding.closed ((NativeBranches.exact ..).mp e) (BinReplay.nativeBinary BinaryBudget.binaryLeaf))
    | succ i => exact noChild a big (BinReplay.nativeBinary BinaryBudget.binaryLeaf) i
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨i,d⟩
  · exact no (f 0) (sub 0)
  exact no i (compose (intoStem 1 _) d)

theorem afterDouble {x : Mono} (big : high (real (graft 0 a))) (bin : binary (real x)) :
    ¬ Enters (double a) (extra a x) := by
  intro e
  obtain ⟨i,d⟩ := NativeBranches.forcedDive _ _ _ _ (show n+1 < n+2 by omega) e
  exact noChild a big bin i (compose (keepDouble a) d)

noncomputable def extend (T : Tree 1) := real (extra a (present T))

theorem extendSize (T : Tree 1) : (extend a T).n = (graft 0 a).nodes.length + T.n := by
  change (extra a (present T)).nodes.length = _
  rw [size,NativeAddresses.size]

theorem highBlock (big : high (real (graft 0 a))) {t : Nat}
    (small : (graft 0 a).nodes.length ≤ t) :
    ∃ xs, TreeLegal (t+1) xs ∧ 7 ≤ xs.length ∧
      ∀ z∈xs, E (real (graft 0 a)) z ∧ (graft 0 a).nodes.length < z.n := by
  obtain ⟨ys,ok,bin,len⟩ := (peakSpec 3 binary).1
  have bound : 5 ≤ ys.length := by
    have h := (LowFork.close 3).trans (Nat.add_le_add_left (show peak 3 CombLevels.Full ≤ peak 3 binary from by
      obtain ⟨zs,g,m,l⟩ := (peakSpec 3 CombLevels.Full).1
      exact l.symm.le.trans ((peakSpec 3 binary).2 zs g
        (fun z k => BinarySplit.binaryOfFull (m z k)))) 3)
    have eq : Cascade.close 3 = 8 := by decide +kernel
    omega
  have play : TreeLegal (t+1+1+1) (ys.map (extend a)) := by
    rw [show t+1+1+1 = 3+t by omega]
    apply DecimalExchange.additiveReplay (f:=extend a) _ _ ok
    · intro x y e
      exact BinReplay.see (cancel a ((NativeBranches.exact ..).mpr e))
    intro x; rw [extendSize]; omega
  have green {u} (k : u∈ys) : binary (real (present u)) :=
    BinReplay.nativeBinary (BinReplay.codeBinary (bin u k))
  let A := graft 0 a
  have cost : (real (MarkerRank.unary A)).n = 1+A.nodes.length := MarkerRank.stemSize 1 _
  refine ⟨real (MarkerRank.unary A) :: real (double a) :: ys.map (extend a),
    ⟨?_,?_,?_,?_,play⟩,by simp; omega,?_⟩
  · rw [cost]; unfold A; omega
  · intro z m e
    rcases List.mem_cons.mp m with rfl|m
    · exact beforeDouble a big ((NativeBranches.exact ..).mpr e)
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
    exact ancestor a big (green k) ((NativeBranches.exact ..).mpr e)
  · change (double a).nodes.length ≤ _
    rw [doubleSize]; omega
  · intro z m e
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
    exact afterDouble a big (green k) ((NativeBranches.exact ..).mpr e)
  intro z m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨(NativeBranches.exact ..).mp (intoStem 1 _),by rw [cost]; unfold A; omega⟩
  rcases List.mem_cons.mp m with rfl|m
  · refine ⟨(NativeBranches.exact ..).mp (keepDouble a),?_⟩
    change _ < (double a).nodes.length
    rw [doubleSize]; omega
  obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
  exact ⟨(NativeBranches.exact ..).mp (keeps a _),by rw [extendSize]; have := y.nonempty; omega⟩

theorem moreHigh {t} (fit : 4 ≤ t) :
    Ternary.finish t + 8 ≤ Ternary.finish (t+1) := by
  obtain ⟨xs,ok,adm,len⟩ := (peakSpec t high).1
  cases xs with
  | nil =>
    have p : TreeLegal t [real (Ternary.frame leaf)] := ⟨fit,by simp,trivial⟩
    have h := (peakSpec t high).2 _ p (List.forall_mem_cons.mpr ⟨Ternary.nonbinary _,by simp⟩)
    rw [←len] at h
    contradiction
  | cons X xs =>
    obtain ⟨n,a,forward,back⟩ := unpack X
    have s : (graft 0 a).nodes.length = X.n :=
      Nat.le_antisymm (ProfileTrees.mono back) (ProfileTrees.mono forward)
    have big : high (real (graft 0 a)) := fun h => adm X (.head _) (BinaryFunding.closed forward h)
    obtain ⟨zs,good,gain,sub⟩ := highBlock a big (s.le.trans ok.1)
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

#print axioms moreHigh
end TreeThree.ExtraCap.Gain
