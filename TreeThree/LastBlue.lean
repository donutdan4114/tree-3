import TreeThree.Forced
import TreeThree.LastStar

/-! The last move requiring blue in every optimum is the single blue vertex.
The singleton can enter any vertex of the appropriate colour. -/
namespace TreeThree.LastBlue
open TreeResearch GlobalExchange Small
open StandardTree (Permit)
open MultiOrder (Only W paint swap)
open FriedmanOrderBridge (TREE)
open ColourOpening (single)

theorem terminal {q t : Nat} (c : Fin q) {P : Tree q → Prop} (fits : 1 ≤ t)
    (one : P (single c)) (has : ∀ T, P T → ∃ v, T.colour v = c)
    {xs : List (Tree q)} (ok : TreeLegal t xs) (allowed : Permit P xs)
    (opt : xs.length = peak t P) :
    ∃ pre Z, xs = pre ++ [Z] ∧ Z.n = 1 ∧ Only c Z := by
  obtain ⟨pre,Z,eq,_,sz,⟨f⟩,_⟩ := LastStar.least one
    (fun T h => (ColourOpening.hit c T).mpr (has T h))
    (s:=t) (xs:=xs) ⟨ok,allowed,opt⟩ (fits.trans (Nat.le_add_right t xs.length))
  exact ⟨pre,Z,eq,sz,fun i => (f.label i).symm⟩

theorem colour {xs : List Bi} (ok : TreeLegal 2 xs) (allowed : ∀ X∈xs, hit X)
    (opt : 2+xs.length = W 0) :
    ∃ pre Z, xs = pre ++ [Z] ∧ Z.n = 1 ∧ Only 0 Z := by
  refine terminal 0 (P:=hit) (by decide) ?_ (fun _ h => OpeningMark.zeroExists h) ok allowed (Nat.add_left_cancel opt)
  exact fun h => (by decide : (0:Fin 2) ≠ 1) (h (0 : Fin 1))

/-- The equivalent formulation using the blue-occurrence predicate. -/
theorem blue {xs : List Bi} (ok : TreeLegal 2 xs) (allowed : Permit FundingTail.hasB xs)
    (opt : 2+xs.length = FundingTail.W) :
    ∃ pre, xs = pre ++ [single (0 : Fin 2)] := by
  obtain ⟨pre,Z,eq,sz,only⟩ := terminal (0:Fin 2) (P:=FundingTail.hasB) (by decide)
    ⟨(0:Fin 1),rfl⟩ (fun _ h => h) ok allowed (Nat.add_left_cancel opt)
  suffices Z = single (0 : Fin 2) from ⟨pre,by rwa [← this]⟩
  cases Z with
  | mk n pos col meet idem comm assoc anc =>
    change n = 1 at sz
    subst n
    have a : col = fun _ => 0 := funext only
    have b : meet = fun _ _ => 0 := funext (fun _ => funext (fun _ => Subsingleton.elim _ _))
    subst col
    subst meet
    rfl

theorem two {xs : List Bi} (ok : TreeLegal 2 xs) (opt : 1+xs.length = TREE 3) :
    ∃ a pre Z Y rest, xs.map (paint a 1) = pre ++ Z :: Y :: rest ∧
      3+pre.length = W 0 ∧ Z.n = 1 ∧ Only 0 Z ∧ Y.n = W 0 ∧
      Permit (Only 1) (Y::rest) := by
  rw [FriedmanOrderBridge.TREE_eq_native] at opt
  obtain ⟨a,marked,Y,rest,eq,legal,allowed,len,size,_,pure,_⟩ := Blocks.all (r:=0) ok opt
  obtain ⟨pre,Z,rfl,sz,blue⟩ := colour legal allowed len
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  exact ⟨a,pre,Z,Y,rest,by simpa using eq,by omega,sz,blue,size,pure⟩

private theorem actual {T : Bi} {a b : Fin 2} (c : Fin 3) (h : Only b (paint a 1 T)) :
    Only (DeleteIndex.skip c (swap a 1 b)) (OpeningEquivalence.includeTree c T) := by
  intro i
  apply congrArg (DeleteIndex.skip c)
  have eq : swap a 1 (T.colour i) = b := h i
  rw [← eq,MultiOrder.swapSwap]

/-- In the original three colours the last blue tree is a singleton on
turn W−1. The next tree is all green and uses its whole budget W. -/
theorem three {xs : List (Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (blue green : Fin 3) (pre : List (Tree 3)) (Z Y : Tree 3) (rest : List (Tree 3)),
      blue ≠ green ∧ xs = pre ++ Z :: Y :: rest ∧
      2+pre.length = W 0 ∧ Z.n = 1 ∧ Only blue Z ∧ Y.n = W 0 ∧
      Permit (Only green) (Y::rest) := by
  cases xs with
  | nil =>
    rw [FriedmanOrderBridge.TREE_eq_native,OpeningEquivalence.exactOpening 2] at opt
    simp at opt
    omega
  | cons first xs =>
    obtain ⟨c,start⟩ := ColourOpening.opening legal.1
    obtain ⟨out,post⟩ := (start xs).mp legal
    obtain ⟨ys,ok,rfl⟩ := (OpeningEquivalence.history (q:=2) c xs 2).mp ⟨post,out⟩
    simp only [List.length_cons,List.length_map] at opt
    obtain ⟨a,pre,Z,Y,rest,eq,len,sz,bl,full,gr⟩ := two ok (by omega)
    obtain ⟨before,postList,rfl,rfl,suffix⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨z,tail,rfl,rfl,more⟩ := List.map_eq_cons_iff.mp suffix
    obtain ⟨y,left,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp more
    let inc := OpeningEquivalence.includeTree c
    refine ⟨DeleteIndex.skip c (swap a 1 0),DeleteIndex.skip c (swap a 1 1),
      first::before.map inc,inc z,inc y,left.map inc,?_,?_,?_,sz,actual c bl,full,?_⟩
    · intro bad
      exact (by decide : (0:Fin 2) ≠ 1) (MultiOrder.swapInj (DeleteIndex.skipInj c bad))
    · simp [inc]
    · rw [List.length_map] at len
      simp only [List.length_cons,List.length_map]
      omega
    · intro T h
      obtain ⟨X,hx,rfl⟩ := List.mem_map.mp (show T ∈ (y::left).map inc from h)
      exact actual c (gr _ (List.mem_map_of_mem hx))

#print axioms terminal
#print axioms colour
#print axioms blue
#print axioms two
#print axioms three
end TreeThree.LastBlue
