import Graft
import CombFrontier
namespace NativeComb
open NativeBranches
abbrev Mono := Tree 1
def leaf : Mono := graft 0 (d:=0) Fin.elim0

theorem ident (s : Mono) : Enters s s :=
  ⟨⟨id,fun h => h,fun _ _ eq => eq,fun _ => rfl,fun _ _ => rfl⟩⟩
theorem compose {s t u : Mono} (a : Enters s t) (b : Enters t u) : Enters s u := by
  obtain ⟨f⟩ := a; obtain ⟨g⟩ := b
  exact ⟨⟨g.f ∘ f.f,fun h => g.valid (f.valid h),fun hx hy eq => f.injective hx hy
    (g.injective (f.valid hx) (f.valid hy) eq),fun h => (g.label (f.valid h)).trans (f.label h),
    fun hx hy => (congrArg g.f (f.infimum hx hy)).trans (g.infimum (f.valid hx) (f.valid hy))⟩⟩

theorem leafAt (t : Mono) : Enters leaf t := by
  have only {a : Address} (h : At leaf [] a) : a=[] := by
    change a∈[]::List.flatMap _ (List.finRange 0) at h
    simpa [List.finRange] using h
  exact ⟨⟨fun _ => [],fun _ => t.root,fun ha hb _ => (only ha).trans (only hb).symm,
      fun _ => Subsingleton.elim _ _,fun _ _ => rfl⟩⟩

def arity : Bool → Nat | false => 1 | true => 2
def arms (a : Bool) (s : Mono) (i : Fin (arity a)) := if i.val=0 then s else leaf
def push (a : Bool) (s : Mono) := graft 0 (arms a s)
def zero (a : Bool) : Fin (arity a) := ⟨0,by cases a <;> decide⟩

theorem notLeaf (a : Bool) (s : Mono) : ¬ Enters (push a s) leaf := by
  intro h
  obtain ⟨j,_⟩ := forcedDive _ _ (arms a s) (dumb s) (by cases a <;> decide) h
  exact j.elim0
where dumb (_ : Mono) : Fin 0 → Mono := Fin.elim0

private theorem sizeOrder {a b : Bool} (f : Fin (arity a) → Fin (arity b))
    (inj : ∀ i j, f i=f j → i=j) : arity a≤arity b := by
  cases a <;> cases b <;> try decide
  change Fin 2 → Fin 1 at f
  have A := (f 0).isLt
  have B := (f 1).isLt
  change (f 0).val<1 at A; change (f 1).val<1 at B
  have eq := inj (0 : Fin 2) (1 : Fin 2) (Fin.ext (by omega))
  exact False.elim ((by decide : (0 : Fin 2)≠1) eq)

theorem step (a b : Bool) (s t : Mono) :
    Enters (push a s) (push b t) ↔
      (arity a≤arity b ∧ Enters s t) ∨ Enters (push a s) t := by
  rw [push,push,constructorLaw]
  constructor
  · rintro (⟨_,f,inj,children⟩|⟨j,e⟩)
    · left; refine ⟨sizeOrder f inj,?_⟩
      have e := children (zero a)
      change Enters s (arms b t (f (zero a))) at e
      unfold arms at e
      split at e
      · exact e
      · exact compose e (leafAt t)
    · unfold arms at e
      split at e
      · exact Or.inr e
      · exact False.elim (notLeaf a s e)
  · rintro (⟨le,sub⟩|dive)
    · refine Or.inl ⟨rfl,fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt le⟩,
        fun i j eq => Fin.ext (congrArg (fun z : Fin (arity b) => z.val) eq),?_⟩
      intro i
      by_cases z : i.val=0
      · simpa [arms,z] using sub
      · simpa [arms,z] using ident leaf
    · exact Or.inr ⟨zero b,by simpa [arms,zero] using dive⟩

def tree : List Bool → Mono
  | [] => leaf
  | a::xs => push a (tree xs)

theorem exactWords (u v : List Bool) :
    Enters (tree u) (tree v) ↔ CombFrontier.native (u.map arity) (v.map arity)=true := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => exact ⟨fun _ => rfl,fun _ => ident leaf⟩
    | cons a u => simp [List.map,CombFrontier.native,tree,notLeaf]
  | cons b v ih =>
    cases u with
    | nil => exact ⟨fun _ => rfl,fun _ => leafAt _⟩
    | cons a u =>
      change Enters (push a (tree u)) (push b (tree v)) ↔ _
      rw [step,ih u,show push a (tree u)=tree (a::u) from rfl,ih (a::u)]
      simp [CombFrontier.native]

theorem sizePush (a : Bool) (s : Mono) : (push a s).nodes.length=arity a+s.nodes.length := by
  cases a <;> simp [push,graft,NativeBranches.childAddresses,arms,arity,List.finRange,List.ofFn_succ,leaf,Nat.add_comm,Nat.add_assoc] <;> omega
theorem sizeTree (w : List Bool) : (tree w).nodes.length=1+(w.map arity).sum := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [tree,sizePush,ih]; omega

theorem nativeWords (u v : List Bool) :
    Nonempty (TreeResearch.Embedding (real (tree u)) (real (tree v))) ↔
      CombFrontier.native (u.map arity) (v.map arity)=true :=
  (NativeBranches.exact ..).symm.trans (exactWords u v)
#print axioms nativeWords
end NativeComb
