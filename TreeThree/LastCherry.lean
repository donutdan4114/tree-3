import TreeThree.PhasePaths
import TreeThree.LastStar

/-! The last turn of each fixed-fork block is its minimum. In particular
the last nonpath of a longest history is the three-vertex cherry. -/
namespace TreeThree.Phase
open TreeResearch GlobalExchange CombLevels
open Fixed (layer)
open FriedmanOrderBridge (TREE)

private theorem zerosFit (xs : List Nat) :
    CombReplay.fits (List.replicate xs.length 0) xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    rw [List.length_cons,List.replicate_succ]
    exact ⟨Nat.zero_le _,ih⟩

/-- The final comb has no unary vertices, for every number of forks. -/
theorem lastLayer {m t : Nat} {xs : List (Tree 1)} (opt : Block t (layer m) xs) :
    ∃ p y, xs = p ++ [y] ∧ layer m y ∧ y.n = 2*m+1 ∧
      Represents y ⟨0,List.replicate m 0⟩ := by
  let w : Word := ⟨0,List.replicate m 0⟩
  have fw : forks w = m := by simp [w,forks]
  have least : ∀ y, layer m y → Nonempty (Embedding (tree w) y) := by
    rintro y ⟨v,rep,fv⟩
    refine FinalLines.comp ((coordOrder (fw.trans fv.symm)).mpr ?_) rep.2.2
    change CombReplay.fits (0 :: List.replicate m 0) (v.initial :: v.runs)
    rw [←fv]
    exact ⟨Nat.zero_le _,zerosFit v.runs⟩
  obtain ⟨p,y,e,h,sz,toW,fromW⟩ := LastStar.ofBlock ⟨w,canonical w,fw⟩ least opt
  have zero : (List.replicate m (0:Nat)).sum = 0 := by
    induction m with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  refine ⟨p,y,e,h,?_,sz.trans (cost w),toW,fromW⟩
  rw [sz,cost,weight,fw]
  simp [w,zero,Nat.add_comm]

/-- Immediately before the final path countdown there is a three-vertex
one-fork comb in the same colour. -/
theorem lastCherry {r : Nat} {xs : List (TreeResearch.Tree (r+3))}
    (legal : TreeLegal 1 xs) (opt : xs.length = TREE (r+3)) :
    ∃ (colour : Fin (r+3)) (pre : List (TreeResearch.Tree (r+3))) (y : Tree 1) (c : List (Tree 1)),
      xs = pre ++ (y :: c).map (MultiOrder.mono colour) ∧
      pre.length + 1 = 2^(z r - 1) - 1 ∧ layer 1 y ∧ y.n = 3 ∧ Represents y ⟨0,[0]⟩ ∧
      Block (2^(z r - 1)) (layer 0) c ∧ c.length = 2^(z r - 1) ∧
      c.map Tree.n = countdown (2^(z r - 1)) ∧ TREE (r+3)+1 = 2^(z r) := by
  obtain ⟨colour,p,b,c,e,when,one,tick,paths,num,sizes,pow⟩ := last legal opt
  obtain ⟨a,y,rfl,hy,sz,rep⟩ := lastLayer one
  refine ⟨colour,p ++ a.map (MultiOrder.mono colour),y,c,?_,?_,hy,sz,rep,paths,num,sizes,pow⟩
  · simp only [e,List.append_assoc,List.singleton_append,List.map_append]
  · simp only [List.length_append,List.length_map,List.length_singleton] at tick ⊢
    omega

#print axioms lastLayer
#print axioms lastCherry
end TreeThree.Phase
