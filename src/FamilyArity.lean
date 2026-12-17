import FamilyNative
import ChartBranches

namespace FamilyArity

variable {q n : Nat}

open StandardTree NativeChildren
open NativeBranches (real graft Enters)
open NativeComb (Mono leaf)
open CompilerMarkers (marker)
open BinaryNative (top whole)

theorem rootCount (c : Fin q) (ks : Fin n→NativeBranches.Tree q) :
    (branches (top (real (graft c ks)))).length=n := by
  let t := top (real (graft c ks))
  apply Nat.le_antisymm
  · apply finiteInjection (fun i : Fin (branches t).length => NativeGraft.unchild ((branches t).get i))
    intro i j eq
    apply getInj (branchesNodup t)
    exact (NativeGraft.childUnchild _).symm.trans ((congrArg (NativeGraft.child c ks) eq).trans (NativeGraft.childUnchild _))
  · apply finiteInjection (fun i => index t (NativeGraft.child c ks i))
    exact fun i j eq => NativeGraft.childInj c ks (BinaryClassification.indexInj t (congrArg Fin.val eq))

private theorem starForces (n : Nat) (p : Point 1) (emb : Below (top (real (marker n 1))) p) :
    ∃ x : V p.tree, Anc p.tree p.root x ∧ n≤(branches (⟨p.tree,x⟩ : Point 1)).length := by
  rcases (nativeMatchOrDive ..).mp emb with ⟨_,g,inj,_⟩|⟨i,dive⟩
  · refine ⟨p.root,refl _,?_⟩
    have bound := finiteInjection (fun j => index p (g (NativeGraft.child 0 (fun _ : Fin n => leaf) j)))
      (fun j k eq => NativeGraft.childInj _ _ (inj _ _ (BinaryClassification.indexInj p (congrArg Fin.val eq))))
    exact bound
  · obtain ⟨x,below,large⟩ := starForces n (pointAt p i) dive
    exact ⟨x,trans i.property.1 below,large⟩
termination_by mass p
decreasing_by exact smaller p _

private theorem starPresent (n : Nat) (p : Point 1) (large : n≤(branches p).length) :
    Below (top (real (marker n 1))) p := by
  let ix (i : Fin n) : Fin (branches p).length := ⟨i.val,Nat.lt_of_lt_of_le i.isLt large⟩
  apply NativeGraft.assign (ks:=fun _ : Fin n => leaf) (Subsingleton.elim _ _) (fun i => (branches p).get (ix i))
  · intro i j eq; exact Fin.ext (congrArg (fun z : Fin (branches p).length => z.val) (getInj (branchesNodup p) eq))
  · exact fun _ => ChartBranches.leafIn _

/-- A native bound on all child counts excludes the corresponding star,
without choosing an address representation of the tree. -/
theorem noNativeStar {d : Nat} {T : TreeResearch.Tree 1}
    (bounded : ∀v : Fin T.n, (branches (⟨T,v⟩ : Point 1)).length ≤ d) :
    ¬Nonempty (TreeResearch.Embedding (real (marker (d+1) 1)) T) := by
  intro hit
  obtain ⟨x,_,large⟩ := starForces (d+1) (top T) (whole.mpr hit)
  exact (Nat.not_succ_le_self d) (Nat.le_trans large (bounded x))

/-- Avoidance of the monochrome (d+1)-star is exactly the ordinary maximum
out-degree bound for every vertex of the realized finite rooted tree. -/
theorem degreeIff (d : Nat) (s : Mono) : PairNative.Degree d s ↔
    ∀x : Fin (real s).n, (branches (⟨real s,x⟩ : Point 1)).length≤d := by
  constructor
  · intro avoid x; apply Nat.le_of_not_gt; intro gt
    exact avoid ((NativeBranches.exact ..).mpr (whole.mp (NativeGraft.comp (starPresent (d+1) ⟨_,x⟩ gt)
      (ChartBranches.region (top (real s)) x (NativeAddresses.above ..)))))
  · intro arity emb
    obtain ⟨x,_,large⟩ := starForces (d+1) (top (real s)) (whole.mpr ((NativeBranches.exact ..).mp emb))
    exact Nat.not_lt_of_ge (arity x) large

noncomputable def image (J : Nat) (p : Fin q → TreeResearch.Tree q) (T : TreeResearch.Tree q) :=
  real (FamilyNative.code J p T)

/-- Native compiler, expressed entirely in terms of finite meet-table
embeddings, exact native root arity, degree at every vertex and tree sizes. -/
theorem nativeCompiler {J q : Nat} (large : 64≤J) (palette : q≤J) (p : Fin q → TreeResearch.Tree q)
    (pure : ∀ k v, (p k).colour v=k) (fit : ∀ k, (p k).n≤J) :
    (∀T, (branches (top (image J p T))).length=J+1) ∧
    (∀T, (∀x : Fin (image J p T).n, (branches (⟨image J p T,x⟩ : Point 1)).length≤J+3) ∧
      (image J p T).n≤(J+3)^(8*J^2)*T.n) ∧
    ∀S T, (∀k, ¬Nonempty (TreeResearch.Embedding (p k) S)) →
      (∀k, ¬Nonempty (TreeResearch.Embedding (p k) T)) →
      Nonempty (TreeResearch.Embedding (image J p S) (image J p T)) → Nonempty (TreeResearch.Embedding S T) := by
  obtain ⟨outer,property,reflects⟩ := FamilyNative.compiler large palette p pure fit
  refine ⟨?_,fun T => ⟨(degreeIff ..).mp (property T).1,(property T).2⟩,reflects⟩
  intro T; obtain ⟨ks,eq⟩ := outer T; unfold image; rw [eq]; exact rootCount 0 ks

#print axioms degreeIff
#print axioms nativeCompiler
end FamilyArity
