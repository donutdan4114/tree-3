import TreeThree.TwoCoordTree

/-! The exact number of shape histories from turn z in a longest play,
with any prescribed final colour. All can use a common earlier prefix. -/
namespace TreeThree.TwoCoord
open TreeResearch GlobalExchange OrdinaryQuadrant
open Fixed (layer)
open Phase (Block Best z countdown)
open StandardTree (Permit)
open FriedmanOrderBridge (TREE)
open Layers (top)
open MultiOrder (designated mono paint)
open TREEn (u)

variable {r : Nat}

theorem large (r : Nat) : 4096 ≤ z r :=
  Nat.le_trans (Optimum.large r) (Layers.run_more 2 (u r)
    (Nat.zero_le (top (u r)-1)))

theorem attained (r : Nat) : ∃ xs : List (TreeResearch.Tree (r+3)),
    TreeLegal 1 xs ∧ xs.length = TREE (r+3) := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  exact (StandardTree.specification _).1

/-- Actual suffix in the original play, with a specified final colour
and one-fork coordinate sequence. No optimality is assumed here. -/
def Ending (colour : Fin (r+3)) (xs : List (TreeResearch.Tree (r+3))) (cells : List Cell) :=
  ∃ pre b c, xs = pre ++ (b ++ c).map (mono colour) ∧ pre.length+1 = z r ∧
    Permit (layer 1) b ∧ b.map read = cells ∧ Permit (layer 0) c ∧
    c.length = 2^(z r-1) ∧ c.map Tree.n = countdown (2^(z r-1))

/-- Every actual optimum has one of the listed endings. -/
theorem every {xs : List (TreeResearch.Tree (r+3))}
    (legal : TreeLegal 1 xs) (opt : xs.length = TREE (r+3)) :
    ∃ colour cells, Ending (r:=r) colour xs cells ∧ cells ∈ histories (z r-3) := by
  obtain ⟨colour,p,b,c,e,h,one,_,zero,n,s,_⟩ := Phase.last legal opt
  have big := large r
  refine ⟨colour,b.map read,⟨p,b,c,e,h,one.1.2.1,rfl,zero.1.2.1,n,s⟩,?_⟩
  apply ((blockCount _).2.2 _).mpr
  exact ⟨b,by rw [show z r-3+3=z r by omega]; exact one,rfl⟩

private theorem unpaint {q t : Nat} {colour : Fin q} {xs : List (Tree 1)}
    (ok : TreeLegal t (xs.map (mono colour))) : TreeLegal t xs := by
  induction xs generalizing t with
  | nil => trivial
  | cons x xs ih =>
    rw [List.map_cons] at ok
    exact ⟨ok.1,fun y m e => ok.2.1 _ (List.mem_map_of_mem m)
      ((MultiOrder.monoOrder colour x y).mpr e),ih ok.2.2⟩

theorem listed {xs : List (TreeResearch.Tree (r+3))} {colour : Fin (r+3)} {cells : List Cell}
    (legal : TreeLegal 1 xs) (opt : xs.length= TREE (r+3))
    (end_ : Ending (r:=r) colour xs cells) : cells ∈ histories (z r-3) := by
  obtain ⟨_,_,b',_,_,_,one,tick,_⟩ := Phase.last legal opt
  obtain ⟨p,b,c,rfl,h,allow,rfl,_,n,_⟩ := end_
  have ok := unpaint (splitLegal legal).2.1
  have valid := (splitLegal ok).1
  rw [Nat.add_comm,h] at valid
  have pow : TREE (r+3)+1=2^(z r) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pow⟩ := Phase.last legal opt
    exact pow
  have big := large r
  have next : 2^(z r) = 2^(z r-1)*2 := by
    rw [←Nat.pow_succ,show (z r-1).succ=z r by omega]
  simp only [List.length_append,List.length_map] at opt
  have best : Best (z r) (layer 1) b := ⟨valid,allow,by rw [←one.1.2.2]; omega⟩
  apply ((blockCount _).2.2 _).mpr
  rw [show z r-3+3=z r by omega]
  exact ⟨b,Phase.layerBlock best (by omega),rfl⟩

private theorem transposed {q : Nat} (a b : Fin q) (x : Tree 1) :
    paint a b (mono a x) = mono b x := by
  change OpeningEquivalence.labels x (fun _ => MultiOrder.swap a b a) = _
  rw [MultiOrder.swapFirst]
  rfl

/-- A single earlier prefix and a single path block work simultaneously
for all optimal one-fork blocks and any chosen final colour. -/
theorem common (colour : Fin (r+3)) :
    ∃ (pre : List (TreeResearch.Tree (r+3))) (paths : List (Tree 1)),
      pre.length+1=z r ∧ Permit (layer 0) paths ∧ paths.length=2^(z r-1) ∧
      paths.map Tree.n=countdown (2^(z r-1)) ∧
      ∀ block, Block (z r) (layer 1) block →
        TreeLegal 1 (pre ++ (block ++ paths).map (mono colour)) ∧
        (pre ++ (block ++ paths).map (mono colour)).length = TREE (r+3) := by
  obtain ⟨xs,legal,opt⟩ := attained r
  obtain ⟨_,d,_,_,p,_,_,_,_,_,hp,len,a,b,comb,rfl,ha,hb,hv,hu,hc⟩ := Phase.all legal opt
  have eq : top (u r) = (top (u r) - 1)+1 := by
    have := Optimum.large r
    unfold top
    omega
  obtain ⟨ab,c,rfl,front,paths⟩ := hc
  rw [eq] at front paths
  obtain ⟨lead,one,rfl,early,old⟩ := front
  have he : u r + lead.length = z r := early.clock
  change Block (z r) (layer 1) one at old
  change Block (Layers.step 1 (z r)) (layer 0) c at paths
  have tick : Layers.step 1 (z r) = 2^(z r-1) := by
    obtain ⟨_,_,_,_,_,_,other,next,_⟩ := Phase.last legal opt
    rw [other.1.2.2,Comb.layer] at next
    exact next
  have finish := paths
  rw [tick] at finish
  obtain ⟨size,sizes⟩ := Phase.finalLayer finish.1
  let base := DeleteIndex.skip d (designated r)
  let first := Phase.play d p (a ++ b ++ lead)
  let pre := first.map (paint base colour)
  have start : pre.length+1=z r := by
    simp only [pre,first,Phase.play,List.length_map,List.length_cons,List.length_append]
    omega
  refine ⟨pre,c,start,finish.1.2.1,size,sizes,?_⟩
  intro block h
  have split : Phase.Divided r p (a ++ b ++ (lead ++ block ++ c)) := by
    refine ⟨hp,len,a,b,_,rfl,ha,hb,hv,hu,?_⟩
    refine ⟨lead ++ block,c,rfl,?_⟩
    rw [eq]
    exact ⟨⟨lead,block,rfl,early,h⟩,paths⟩
  obtain ⟨valid,best⟩ := Phase.assemble d split
  have out : Phase.play d p (a ++ b ++ (lead ++ block ++ c)) =
      first ++ (block ++ c).map (mono base) := by
    simp only [first,Phase.play,List.map_append,List.map_map,List.append_assoc,List.cons_append]
    rfl
  rw [out] at valid best
  have painted := MultiOrder.paintLegal base colour valid
  rw [List.map_append,List.map_map] at painted
  have same : paint base colour ∘ mono base = mono colour := funext (transposed base colour)
  rw [same] at painted
  refine ⟨painted,?_⟩
  simpa only [pre,List.length_append,List.length_map] using best

theorem occurs (colour : Fin (r+3)) {cells : List Cell} (m : cells ∈ histories (z r-3)) :
    ∃ xs, TreeLegal 1 xs ∧ xs.length = TREE (r+3) ∧ Ending (r:=r) colour xs cells := by
  obtain ⟨pre,c,h,allow,n,s,replay⟩ := common (r:=r) colour
  obtain ⟨b,one,rfl⟩ := ((blockCount _).2.2 _).mp m
  have := large r
  rw [show z r-3+3=z r by omega] at one
  obtain ⟨ok,num⟩ := replay b one
  exact ⟨_,ok,num,pre,b,c,rfl,h,one.1.2.1,rfl,allow,n,s⟩

/-- The duplicate-free enumeration is exact for any fixed final colour
in the original game. The paths are uniquely determined by their sizes. -/
theorem suffixCount (colour : Fin (r+3)) :
    (histories (z r-3)).Nodup ∧
    (histories (z r-3)).length = (TREE (r+3)+1)/8 ∧
    ∀ cells, cells ∈ histories (z r-3) ↔
      ∃ xs, TreeLegal 1 xs ∧ xs.length = TREE (r+3) ∧ Ending (r:=r) colour xs cells := by
  obtain ⟨xs,ok,num⟩ := attained r
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pow⟩ := Phase.last ok num
  have big := large r
  have prod : 2^(z r) = 2^(z r-3)*8 := by
    rw [show 8=2^3 by decide,←Nat.pow_add,show z r-3+3=z r by omega]
  refine ⟨(count _).1,by rw [(count _).2.1,pow,prod]; omega,?_⟩
  intro cells
  exact ⟨occurs colour,fun ⟨_,l,o,e⟩ => listed l o e⟩

#print axioms every
#print axioms common
#print axioms suffixCount
end TreeThree.TwoCoord
