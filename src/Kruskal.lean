import Higman
namespace NativeWQO
open MinimalBad

theorem kruskal {α : Type} {R : α → α → Prop} {q : Nat}
    (root : α → Fin q) (children : α → List α) (rank : α → Nat)
    (drop : ∀ {x y}, x ∈ children y → rank x<rank y)
    (dive : ∀ {x y z}, R x y → y ∈ children z → R x z)
    (matchRoot : ∀ {x y}, root x=root y → Sub R (children x) (children y) → R x y) :
    Good R := by
  classical
  intro original bad
  obtain ⟨f,fb,least⟩ := minimal rank ⟨original,bad⟩
  let child (x y : α) := x ∈ children y
  have smaller := smallGood (child:=child) fb least drop dive
  have finite : Good (fun i j : Fin q => i=j) := by
    intro g gb
    obtain ⟨i,j,ij,_,eq⟩ := pigeon q (fun i => (g i).val) (fun i _ => (g i).isLt)
    exact gb i j ij (Fin.ext eq)
  obtain ⟨s,inc,col⟩ := clique finite (fun i => root (f i))
  let word (n : Nat) : List (Under child f) :=
    (children (f (s n))).attachWith _ (fun _ hx => ⟨s n,hx⟩)
  have proj (n : Nat) : (word n).map Subtype.val=children (f (s n)) := by
    simp [word]
  apply higman smaller word
  intro i j ij sub
  apply fb (s i) (s j) (inc i j ij)
  apply matchRoot (col i j ij)
  rw [←proj i,←proj j]
  exact mapSub Subtype.val sub

/-- Subsequence matching supplies distinct target members whenever the target list
has no duplicates. Source positions with the same value need only one witness. -/
theorem select {α : Type} {R : α → α → Prop} {xs ys : List α} (sub : Sub R xs ys)
    (unique : ys.Nodup) :
    ∃ g : {x // x∈xs} → {y // y∈ys},
      (∀ x z, g x=g z → x=z) ∧ ∀ x, R x.val (g x).val := by
  classical
  induction sub with
  | nil => exact ⟨fun x => False.elim (List.not_mem_nil x.property),
                  fun x => False.elim (List.not_mem_nil x.property),
                  fun x => False.elim (List.not_mem_nil x.property)⟩
  | @skip xs ys y sub ih =>
    obtain ⟨g,inj,rel⟩ := ih (List.nodup_cons.mp unique).2
    exact ⟨fun x => ⟨(g x).val,List.mem_cons_of_mem y (g x).property⟩,
      fun _ _ eq => inj _ _ (Subtype.ext (congrArg (fun t : {b // b∈y::ys} => t.val) eq)),rel⟩
  | @take x y xs ys xy sub ih =>
    obtain ⟨g,inj,rel⟩ := ih (List.nodup_cons.mp unique).2
    let f (a : {a // a∈x::xs}) : {b // b∈y::ys} :=
      if e : a.val=x then ⟨y,by simp⟩ else
        let b := g ⟨a.val,(List.mem_cons.mp a.property).resolve_left e⟩
        ⟨b.val,List.mem_cons_of_mem y b.property⟩
    refine ⟨f,?_,?_⟩
    · intro a b eq
      have val := congrArg Subtype.val eq
      dsimp [f] at val
      split at val <;> split at val
      · rename_i ea eb; exact Subtype.ext (ea.trans eb.symm)
      · rename_i ea eb
        let t := g ⟨b.val,(List.mem_cons.mp b.property).resolve_left eb⟩
        change y=t.val at val
        exact False.elim ((List.nodup_cons.mp unique).1 (val.symm ▸ t.property))
      · rename_i ea eb
        let t := g ⟨a.val,(List.mem_cons.mp a.property).resolve_left ea⟩
        change t.val=y at val
        exact False.elim ((List.nodup_cons.mp unique).1 (val ▸ t.property))
      · exact Subtype.ext (congrArg (fun t : {b // b∈xs} => t.val) (inj _ _ (Subtype.ext val)))
    · intro a
      dsimp [f]; split
      · rename_i e; simpa [e] using xy
      · rename_i ne; exact rel ⟨a.val,(List.mem_cons.mp a.property).resolve_left ne⟩
#print axioms kruskal
end NativeWQO
