import TreeThree.ExtraCapGainRoot

/-! Between the two-leaf extension of X and the extensions by a
single binary branch, insert two trees that change existing branches.
Their sizes are |X|+3 and |X|+2, in that order. -/
namespace TreeThree.HighInsert
open NativeComb (Mono leaf compose ident)
open NativeBranches (Enters real graft constructorLaw)
open CompilerMarkers (embSize enterChild)
open BinaryFunding (binary)
open BinarySplit (high)
open MarkerRank (unary intoStem sizeGraft)
open ExtraCap.Gain

variable {n m : Nat} {a b : Fin n → Mono} {d : Fin m → Mono} {i : Fin n} {z : Mono}

structure Patch (a b : Fin n → Mono) (k : Nat) : Prop where
  size : (graft 0 b).nodes.length = (graft 0 a).nodes.length + k
  keep : Enters (graft 0 a) (graft 0 b)
  avoid (j : Fin n) : ¬ Enters (graft 0 a) (b j)
  reject {x : Mono} (bin : binary (real x)) : ¬ Enters (graft 0 b) (extra a x)

theorem Patch.noParent {k} (h : Patch a b k) :
    ¬ Enters (unary (graft 0 a)) (graft 0 b) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨j,dive⟩
  · exact h.avoid (f 0) (sub 0)
  exact h.avoid j (compose (intoStem 1 _) dive)

theorem Patch.noDouble {k} (h : Patch a b k) :
    ¬ Enters (double a) (graft 0 b) := by
  intro e
  obtain ⟨j,dive⟩ := NativeBranches.forcedDive _ _ _ _ (show n < n+2 by omega) e
  exact h.avoid j (compose (keepDouble a) dive)

def plug (a : Fin n → Mono) (i : Fin n) (z : Mono) (j : Fin n) :=
  if j=i then z else a j

theorem plugSize (a : Fin n → Mono) (i : Fin n) (z : Mono) :
    (graft 0 (plug a i z)).nodes.length + (a i).nodes.length =
    (graft 0 a).nodes.length + z.nodes.length := by
  have each (L : List (Fin n)) (nd : L.Nodup) (mem : i ∈ L) :
      (L.map (fun j => (plug a i z j).nodes.length)).sum + (a i).nodes.length =
      (L.map (fun j => (a j).nodes.length)).sum + z.nodes.length := by
    induction L with
    | nil => contradiction
    | cons j L ih =>
      obtain ⟨no,uniq⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,plug]
      by_cases eq : j=i
      · subst j
        have same : L.map (fun j => (plug a i z j).nodes.length) =
            L.map (fun j => (a j).nodes.length) := by
          apply List.map_congr_left
          intro j m
          rw [plug,if_neg (show j ≠ i from fun e => no (e ▸ m))]
        rw [if_pos rfl,same]; omega
      have := ih uniq ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      rw [if_neg eq]; omega
  rw [sizeGraft,sizeGraft]
  have := each _ (List.nodup_finRange n) (List.mem_finRange i)
  omega

theorem keepsPlug (h : Enters (a i) z) : Enters (graft 0 a) (graft 0 (plug a i z)) := by
  refine (constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ e => e,?_⟩)
  intro j
  change Enters (a j) (plug a i z j)
  unfold plug
  split
  · subst j; exact h
  exact ident _

theorem onePatch {k : Nat} (big : high (real (graft 0 a)))
    (h : Enters (a i) z) (sz : z.nodes.length = (a i).nodes.length + k)
    (wide : high (real z)) (no : ¬ Enters (graft 0 a) z)
    (larger : ∀ j, (a j).nodes.length < z.nodes.length) :
    Patch a (plug a i z) k := by
  have keep := keepsPlug h
  refine ⟨by have := plugSize a i z; omega,keep,?_,?_⟩
  · intro j
    unfold plug
    split
    · exact no
    exact fun e => Nat.not_le_of_gt (smaller a j) (embSize e)
  intro x bin e
  rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨j,dive⟩
  · have entry := sub i
    rw [plug,if_pos rfl] at entry
    cases eq : f i using Fin.cases with
    | zero =>
      rw [eq] at entry
      exact wide (BinaryFunding.closed ((NativeBranches.exact ..).mp entry) bin)
    | succ j =>
      rw [eq] at entry
      exact Nat.not_le_of_gt (larger j) (embSize entry)
  exact noChild a big bin j (compose keep dive)

theorem branching (arity : 3 ≤ m) (d : Fin m → Mono) : high (real (graft 0 d)) := by
  intro bin
  apply (BinaryNative.binaryIff _).mp bin
  apply BinaryNative.whole.mpr
  apply (NativeBranches.exact ..).mp
  exact (MarkerRank.constructor 3 0 d).mpr (.inl ⟨Fin.castLE arity,
    fun _ _ h => Fin.ext (congrArg (Fin.val (n:=m)) h),fun _ => NativeComb.leafAt _⟩)

theorem childBarrier (i : Fin n)
    (h : ∀ j, (d j).nodes.length < (a i).nodes.length) :
    ¬ Enters (graft 0 a) (graft 0 d) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,_,sub⟩|⟨j,dive⟩
  · exact Nat.not_le_of_gt (h (f i)) (embSize (sub i))
  exact Nat.not_le_of_gt ((h j).trans (smaller a i)) (embSize dive)

theorem addLeaf {r : Nat} (large : 1 < r) (less : ∀ j, (d j).nodes.length < r)
    (k : Fin (m+1)) : (put d leaf k).nodes.length < r := by
  cases k using Fin.cases with
  | zero => exact large
  | succ j => exact less j

theorem branchCase (big : high (real (graft 0 a))) (maximal : ∀ j, (a j).nodes.length ≤ (a i).nodes.length)
    (large : 1 < (a i).nodes.length) :
    ∃ b c, Patch a b 3 ∧ Patch a c 2 := by
  obtain ⟨m,d,f,g⟩ := unpack (real (a i))
  have af := (NativeBranches.exact ..).mpr f
  have sz : (graft 0 d).nodes.length = (a i).nodes.length :=
    Nat.le_antisymm (embSize ((NativeBranches.exact ..).mpr g)) (embSize af)
  have pos : 1 ≤ m := by
    by_contra bad
    have : m = 0 := by omega
    subst m
    rw [sizeGraft] at sz
    simp at sz
    omega
  have below (j) : (d j).nodes.length < (a i).nodes.length := (smaller d j).trans_eq sz
  let d₂ := put (put d leaf) leaf
  let d₃ := put d₂ leaf
  have small₂ : ∀ j, (d₂ j).nodes.length < (a i).nodes.length :=
    addLeaf large (addLeaf large below)
  have small₃ : ∀ j, (d₃ j).nodes.length < (a i).nodes.length := addLeaf large small₂
  have k₂ : Enters (a i) (graft 0 d₂) := compose af (keepDouble d)
  have k₃ : Enters (a i) (graft 0 d₃) := compose k₂ (keeps d₂ leaf)
  have s₂ : (graft 0 d₂).nodes.length = (a i).nodes.length + 2 := (doubleSize d).trans (by rw [sz])
  have s₃ : (graft 0 d₃).nodes.length = (a i).nodes.length + 3 := (size d₂ leaf).trans (by rw [s₂]; rfl)
  exact ⟨_,_,onePatch big k₃ s₃ (branching (by omega) _) (childBarrier i small₃)
      (fun j => by have := maximal j; omega),
    onePatch big k₂ s₂ (branching (by omega) _) (childBarrier i small₂)
      (fun j => by have := maximal j; omega)⟩


theorem leavesCase (big : high (real (graft 0 a))) (fit : 5 ≤ (graft 0 a).nodes.length)
    (tiny : ∀ j, (a j).nodes.length = 1) :
    ∃ b c, Patch a b 3 ∧ Patch a c 2 := by
  have count : (graft 0 a).nodes.length = 1+n := by
    rw [sizeGraft]
    simp only [tiny,List.map_const']
    simp
  have total : 4 ≤ n := by omega
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have t : (Ternary.frame (a i)).nodes.length = (a i).nodes.length + 3 := Ternary.size _
  have entry : Enters (a i) (Ternary.frame (a i)) :=
    enterChild _ (Ternary.arms (a i)) 2 (ident _)
  have first := onePatch big entry t (Ternary.nonbinary _)
    (fun e => by have := embSize e; have := tiny i; omega)
    (fun k => by rw [tiny,t,tiny]; decide)
  let b := plug a i (unary (a i))
  let c := plug b j (unary (a j))
  have bj : b j = a j := by simp [b,plug,ne.symm]
  have ci : c i = unary (a i) := by simp [c,b,plug,ne]
  have cj : c j = unary (a j) := by simp [c,plug]
  have one (x) : (unary (a x)).nodes.length = 2 := (MarkerRank.stemSize 1 _).trans (by rw [tiny])
  have keep : Enters (graft 0 a) (graft 0 c) := compose
    (keepsPlug (i:=i) (intoStem 1 _)) (keepsPlug (a:=b) (i:=j) (by rw [bj]; exact intoStem 1 _))
  refine ⟨_,c,first,?_,keep,?_,?_⟩
  · have x := plugSize a i (unary (a i))
    have y := plugSize b j (unary (a j))
    change (graft 0 b).nodes.length + _ = _ at x
    change (graft 0 c).nodes.length + _ = _ at y
    rw [one] at x
    rw [one,bj] at y
    have := tiny i
    have := tiny j
    omega
  · intro k e
    have h := embSize e
    unfold c b plug at h
    split at h
    · rw [one] at h; omega
    split at h
    · rw [one] at h; omega
    rw [tiny] at h; omega
  intro x bin e
  rcases (constructorLaw ..).mp e with ⟨_,f,inj,sub⟩|⟨k,dive⟩
  · have fixed (l : Fin n) (e : (c l).nodes.length = 2) : f l = 0 := by
      have ls := embSize (sub l)
      rw [e] at ls
      cases eq : f l using Fin.cases with
      | zero => rfl
      | succ k =>
        rw [eq] at ls
        change 2 ≤ (a k).nodes.length at ls
        rw [tiny] at ls
        contradiction
    exact ne (inj i j ((fixed i (by rw [ci,one])).trans (fixed j (by rw [cj,one])).symm))
  exact noChild a big bin k (compose keep dive)

theorem patches (big : high (real (graft 0 a))) (fit : 5 ≤ (graft 0 a).nodes.length) :
    ∃ b c, Patch a b 3 ∧ Patch a c 2 := by
  have pos : 0 < n := by
    by_contra bad
    have : n = 0 := by omega
    subst n
    rw [sizeGraft] at fit
    simp at fit
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun k => (a k).nodes.length)
    ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  have max (j) : (a j).nodes.length ≤ (a i).nodes.length := h j (Finset.mem_univ _)
  by_cases large : 1 < (a i).nodes.length
  · exact branchCase big max large
  exact leavesCase big fit (fun j => by have := max j; have := MarkerRank.positive (a j); omega)

#print axioms patches
end TreeThree.HighInsert
