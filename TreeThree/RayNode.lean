import TreeThree.TrioNextAdaptive
import NativeChartExtraction

/-! One-colour rooted trees built from an arbitrary finite list of children.
The embedding may dive below the root, but only at a strict size loss. -/
noncomputable section
namespace TreeThree.RayShape
open TreeResearch
open ProfileTrees (E)
open NativeBranches (real graft Enters constructorLaw)
open NativeComb (Mono)
open NativeAddresses (present)
variable {d e : Nat} {A B : Tree 1} {f : Fin d → Tree 1} {g : Fin e → Tree 1}

def node (f : Fin d → Tree 1) := real (graft 0 (fun i => present (f i)))

theorem total (f : Fin d → Tree 1) : (node f).n = 1+∑ i, (f i).n := by
  change (graft 0 (fun i => present (f i))).nodes.length = _
  rw [MarkerRank.sizeGraft]
  simp [NativeAddresses.size,List.finRange,List.map_ofFn,Function.comp_def,List.sum_ofFn]

theorem smaller (f : Fin d → Tree 1) (i : Fin d) : (f i).n < (node f).n := by
  rw [total]
  have h : (f i).n ≤ ∑ j, (f j).n :=
    Finset.single_le_sum (f:=fun j => (f j).n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem forth (A : Tree 1) : E A (real (present A)) :=
  ⟨(NativeAddresses.isomorphism A).choose⟩

theorem back (A : Tree 1) : E (real (present A)) A := by
  obtain ⟨_,g,_⟩ := NativeAddresses.isomorphism A
  exact ⟨g⟩

theorem convertE : Enters (present A) (present B) ↔ E A B := by
  rw [Enters,NativeBranches.exact]
  exact ⟨fun h => ProfileTrees.law.trans (forth _) (ProfileTrees.law.trans h (back _)),
    fun h => ProfileTrees.law.trans (back _) (ProfileTrees.law.trans h (forth _))⟩

theorem child (f : Fin d → Tree 1) (i : Fin d) : E (f i) (node f) :=
  ProfileTrees.law.trans (forth _) ((NativeBranches.exact ..).mp
    (CompilerMarkers.enterChild _ (fun j => present (f j)) i (NativeComb.ident _)))

theorem align (p : Fin d → Fin e) (inj : Function.Injective p) (sub : ∀ i, E (f i) (g (p i))) :
    E (node f) (node g) :=
  (NativeBranches.exact ..).mp ((constructorLaw ..).mpr
    (.inl ⟨rfl,p,fun _ _ => @inj _ _,fun i => convertE.mpr (sub i)⟩))

theorem project (h : E (node f) (node g)) :
    (∃ p : Fin d → Fin e, Function.Injective p ∧ ∀ i, E (f i) (g (p i))) ∨
      ∃ j, E (node f) (g j) := by
  rcases (constructorLaw ..).mp ((NativeBranches.exact ..).mpr h) with ⟨_,p,inj,s⟩|⟨j,m⟩
  · exact .inl ⟨p,fun {_ _} => inj _ _,fun i => convertE.mp (s i)⟩
  · exact .inr ⟨j,ProfileTrees.law.trans ((NativeBranches.exact ..).mp m) (back _)⟩

theorem atRoot (h : E (node f) (node g)) (bound : (node g).n ≤ (node f).n) :
    ∃ p : Fin d → Fin e, Function.Injective p ∧ ∀ i, E (f i) (g (p i)) := by
  rcases project h with a|⟨j,u⟩
  · exact a
  exact (not_le_of_gt (smaller g j) (bound.trans (ProfileTrees.mono u))).elim

theorem arity (h : E (node f) (node g)) (bound : (node g).n ≤ (node f).n) : d ≤ e := by
  obtain ⟨p,i,_⟩ := atRoot h bound
  exact NativeChildren.finiteInjection p (fun _ _ => @i _ _)

private theorem native (T : Tree 1) :
    ∃ n, ∃ a : Fin n → Mono, E T (real (graft 0 a)) ∧ E (real (graft 0 a)) T := by
  have h := (NativeChartExtraction.describes (BinaryNative.top T)).1
  have l := BinaryNative.whole.mp h.1
  have r := BinaryNative.whole.mp h.2
  generalize NativeChartExtraction.describe (BinaryNative.top T) = form at l r
  cases form with
  | node k m n xs =>
    rw [NativeCharts.build] at l r
    cases k with
    | zero => exact ⟨_,(NativeCharts.arms m n (xs.map NativeCharts.build)).get,l,r⟩
    | succ k => exact ⟨1,fun _ => MarkerRank.stem k
        (NativeCharts.base m n (xs.map NativeCharts.build)),l,r⟩

theorem split (T : Tree 1) :
    ∃ d, ∃ f : Fin d → Tree 1, E T (node f) ∧ E (node f) T ∧ T.n = (node f).n := by
  obtain ⟨n,a,l,r⟩ := native T
  let f i := real (a i)
  have u : E T (node f) := ProfileTrees.law.trans l ((NativeBranches.exact ..).mp
    ((constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ e => e,
      fun i => (NativeBranches.exact ..).mpr (forth (f i))⟩)))
  have v : E (node f) T := ProfileTrees.law.trans ((NativeBranches.exact ..).mp
    ((constructorLaw ..).mpr (.inl ⟨rfl,id,fun _ _ e => e,
      fun i => (NativeBranches.exact ..).mpr (back (f i))⟩))) r
  exact ⟨_,f,u,v,Nat.le_antisymm (ProfileTrees.mono u) (ProfileTrees.mono v)⟩

#print axioms split
#print axioms atRoot
end TreeThree.RayShape
end
