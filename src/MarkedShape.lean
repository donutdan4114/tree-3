import MarkedWeights

/-! A finite rooted tree in which every vertex is written explicitly. The
number of vertices with at least two children is monotone for the full native
embedding order, including embeddings that send the source root into a child. -/
namespace MarkedShape
open MarkedWeights
open NativeBranches (graft Enters constructorLaw)
open NativeComb (Mono)
inductive Rose where
  | node (kids : List Rose)

def realise : Rose → Mono
  | .node xs => graft 0 (fun i : Fin xs.length => realise (xs.get i))
termination_by t => sizeOf t
decreasing_by have h := List.sizeOf_lt_of_mem (xs.get_mem i); simp only [List.get_eq_getElem] at *; simp_wf; omega

def flag (P : Prop) [Decidable P] := if P then 1 else 0

theorem flagMono {P Q : Prop} [Decidable P] [Decidable Q] (h : P→Q) : flag P≤flag Q := by
  unfold flag; split <;> split <;> simp_all

def branching : Rose → Nat
  | .node xs => flag (2≤xs.length)+(xs.map branching).sum

theorem childBranch (xs : List Rose) (i : Fin xs.length) : branching (xs.get i)≤branching (.node xs) := by
  rw [branching]
  have := NativeChildren.memberBound (List.mem_map_of_mem (f:=branching) (xs.get_mem i)); omega

theorem branchMono (s t : Rose) (h : Enters (realise s) (realise t)) : branching s≤branching t := by
  cases t with
  | node ys =>
    cases s with
    | node xs =>
      rw [realise,realise] at h
      rcases (constructorLaw ..).mp h with ⟨_,f,inj,maps⟩|⟨j,dive⟩
      · have head := flagMono (P:=2≤xs.length) (Q:=2≤ys.length)
          (fun a => Nat.le_trans a (NativeChildren.finiteInjection f inj))
        have sub := mapBound (a:=fun i => branching (xs.get i)) (b:=fun i => branching (ys.get i))
          inj (fun i => branchMono (xs.get i) (ys.get (f i)) (maps i))
        rw [totalGet,totalGet] at sub
        simp only [branching]; omega
      · exact Nat.le_trans (branchMono (.node xs) (ys.get j) (by rwa [realise])) (childBranch ys j)
termination_by sizeOf t
decreasing_by
  all_goals subst t; simp_wf
  · have h := List.sizeOf_lt_of_mem (ys.get_mem (f i)); simp only [List.get_eq_getElem] at h; omega
  · have h := List.sizeOf_lt_of_mem (ys.get_mem j); simp only [List.get_eq_getElem] at h; omega

def inflate : Nat → Rose → Rose
  | 0,x => x
  | n+1,x => .node [inflate n x]

theorem inflateSize (a : Nat) (s : Rose) : branching (inflate a s)=branching s := by
  induction a with
  | zero => rfl
  | succ a ih => simp [inflate,branching,flag,ih]

theorem realiseInflate (a : Nat) (s : Rose) :
    realise (inflate a s)=MarkerRank.stem a (realise s) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [inflate,realise,MarkerRank.stem,MarkerRank.unary]
    apply congrArg (graft 0); funext i
    change Fin 1 at i
    have e : i=0 := Subsingleton.elim _ _
    subst i; exact ih

inductive Plan where
  | node (run : Nat) (kids : List Plan)

def raw : Plan → Rose
  | .node r cs => inflate r (.node (cs.map raw))

def tree (c : Plan) := realise (raw c)
def mass (c : Plan) := branching (raw c)

theorem massNode (n : Nat) (cs : List Plan) : mass (.node n cs)=flag (2≤cs.length)+(cs.map mass).sum := by
  simp only [mass,raw,inflateSize,branching,List.length_map,List.map_map,Function.comp_def]; rfl

theorem graftCast {n m : Nat} (eq : n=m) (f : Fin n → Mono) (g : Fin m → Mono)
    (same : ∀i, f i=g (i.cast eq)) : graft 0 f=graft 0 g := by
  subst m; exact congrArg (graft 0) (funext same)

theorem treeNode (n : Nat) (cs : List Plan) : tree (.node n cs)=MarkerRank.stem n
    (graft 0 (fun i : Fin cs.length => tree (cs.get i))) := by
  rw [tree,raw,realiseInflate,realise]
  apply congrArg (MarkerRank.stem n)
  apply graftCast (List.length_map _)
  intro i
  simp only [List.get_eq_getElem,List.getElem_map,Fin.coe_cast,tree]

def Regular : Plan → Prop
  | .node _ cs => cs.length≠1 ∧ ∀c∈cs, Regular c

end MarkedShape
