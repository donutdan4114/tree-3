import TreeThree.PhaseComb
import TreeThree.Forced

/-! Force the phases of an actual optimum after one global renaming.
The three-colour specialization includes the restrictions on turns 2–4. -/
namespace TreeThree.Phase
open TreeResearch GlobalExchange
open StandardTree (Permit)
open MultiOrder (W Only designated paint flat)
open OpeningEquivalence (includeTree)
open FriedmanOrderBridge (TREE)
open BinarySplit (high low v)
open TREEn (u)
open CombLevels (Full)
open Layers (top)

variable {r : Nat}

/-- All remaining colours are named once. The first part must use some
colour other than the final one in each term. The final one-colour part is
recorded before repainting. -/
def Divided (r : Nat) (p : List (TreeResearch.Tree (r+2))) (rest : List (Tree 1)) : Prop :=
  Best 2 (fun x => ¬Only (designated r) x) p ∧ 2+p.length = W r ∧
    ∃ a b c, rest = a ++ b ++ c ∧ Block (W r) high a ∧ Block (v r) low b ∧
      W r + a.length = v r ∧ v r + b.length = u r ∧
      Schedule (u r) 0 (top (u r) + 1) c

private theorem restore {q : Nat} {d : Fin q} {xs : List (Tree q)}
    (h : Permit (Only d) xs) : (xs.map flat).map (MultiOrder.mono d) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [ih (fun y k => h _ (.tail _ k))]
    have col : (fun _ : Fin x.n => d) = x.colour := (funext (h x (.head _))).symm
    have eq : MultiOrder.mono d (flat x) = x := by
      change OpeningEquivalence.labels x (fun _ => d) = x
      rw [col]
      rfl
    rw [eq]

theorem afterFirst {xs : List (TreeResearch.Tree (r+2))} (legal : TreeLegal 2 xs)
    (opt : 1 + xs.length = TREE (r+3)) :
    ∃ swap p rest, xs.map (paint swap (designated r)) =
      p ++ rest.map (MultiOrder.mono (designated r)) ∧ Divided r p rest := by
  rw [FriedmanOrderBridge.TREE_eq_native] at opt
  obtain ⟨swap,p,y,ys,eq,ok,perm,len,_,game,pure,tail⟩ := Blocks.all legal opt
  have legalOne := MultiOrder.transferOn (Only (designated r)) flat
    (fun _ _ a b e => MultiOrder.flatOrder a b e) (fun _ => Nat.le_refl _) pure game
  have best : Best (W r) (fun _ => True) ((y::ys).map flat) :=
    ⟨legalOne,fun _ _ => trivial,by rw [List.length_map]; exact tail⟩
  obtain ⟨a,b,c,e,ha,hb,hc,hv,hu⟩ := boundaries best
  refine ⟨swap,p,(y::ys).map flat,by rw [restore pure,eq],⟨ok,perm,?_⟩,
    len,a,b,c,e,ha,hb,hv,hu,comb (Optimum.large r) hc.1⟩
  unfold W at len
  omega

/-- Every actual longest play on r+3 colours decomposes with these cuts.
The map removing the first singleton's colour is inverted by includeTree.
No term is replaced by another shape. -/
theorem all {xs : List (TreeResearch.Tree (r+3))} (legal : TreeLegal 1 xs) (opt : xs.length = TREE (r+3)) :
    ∃ (first : TreeResearch.Tree (r+3)) (d : Fin (r+3)) (ys : List (TreeResearch.Tree (r+2)))
      (swap : Fin (r+2)) (p : List (TreeResearch.Tree (r+2))) (rest : List (Tree 1)),
      xs = first :: ys.map (includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint swap (designated r)) = p ++ rest.map (MultiOrder.mono (designated r)) ∧
      Divided r p rest := by
  cases xs with
  | nil =>
    rw [FriedmanOrderBridge.TREE_eq_native,OpeningEquivalence.exactOpening (r+2)] at opt
    simp at opt
    omega
  | cons first xs =>
    have size : first.n = 1 := by have := legal.1; have := first.nonempty; omega
    let d := first.colour ⟨0,first.nonempty⟩
    have pure : Only d first := by
      intro i
      exact congrArg first.colour (show i = ⟨0,first.nonempty⟩ by apply Fin.ext; omega)
    have absent (T : TreeResearch.Tree (r+3)) (m : T∈xs) (v : Fin T.n) (e : T.colour v = d) : False := by
      apply legal.2.1 T m
      exact ⟨⟨fun _ => v,fun {i j} _ => by apply Fin.ext; omega,
        fun i => e.trans (pure i).symm,fun _ _ => (T.idem v).symm⟩⟩
    obtain ⟨ys,ok,rfl⟩ := (OpeningEquivalence.history (q:=r+2) d xs 2).mp ⟨legal.2.2,absent⟩
    simp only [List.length_cons,List.length_map] at opt
    obtain ⟨s,p,rest,e,h⟩ := afterFirst (r:=r) ok (by omega)
    exact ⟨first,d,ys,s,p,rest,rfl,size,pure,e,h⟩

/-- In three colours the *same* renaming works for the forced opening
and for every later cut. -/
theorem three {xs : List (Tree 3)} (legal : TreeLegal 1 xs) (opt : xs.length = TREE 3) :
    ∃ (first : Tree 3) (d : Fin 3) (ys : List (Tree 2)) (swap : Fin 2) (p : List (Tree 2)) (rest : List (Tree 1)),
      xs = first :: ys.map (includeTree d) ∧ first.n = 1 ∧ Only d first ∧
      ys.map (paint swap 1) = p ++ rest.map (MultiOrder.mono 1) ∧
      Forced.Starts p ∧ Divided 0 p rest := by
  obtain ⟨first,d,ys,s,p,rest,e,size,pure,eq,h⟩ := all (r:=0) legal opt
  exact ⟨first,d,ys,s,p,rest,e,size,pure,eq,
    Forced.colour h.1.1 h.1.2.1 h.2.1,h⟩

set_option exponentiation.threshold 1200

/-- The normalized play assembled from the first singleton, a colour
history, and the chosen one-colour blocks. -/
def play (d : Fin (r+3)) (p : List (TreeResearch.Tree (r+2))) (rest : List (Tree 1)) :=
  ColourOpening.single d :: (p ++ rest.map (MultiOrder.mono (designated r))).map (includeTree d)

private theorem oneColour {p : List (TreeResearch.Tree (r+2))} {rest : List (Tree 1)}
    (h : Divided r p rest) : Best (W r) (fun _ => True) rest := by
  obtain ⟨_,_,a,b,c,rfl,ha,hb,hv,hu,hc⟩ := h
  have ab := DecimalExchange.join ha.1.1 (by rw [hv]; exact hb.1.1)
    (fun x m y n e => ha.1.2.1 x m (BinaryFunding.closed e (hb.1.2.1 y n).1))
  have non : Permit OuterAbsorption.Noncomb (a++b) := by
    intro x m
    rcases List.mem_append.mp m with m|m
    · exact fun f => ha.1.2.1 x m (BinarySplit.binaryOfFull f)
    exact (hb.1.2.1 x m).2
  have best := (combIff (Optimum.large r)).mpr hc
  have clock : W r + (a++b).length = u r := by
    rw [List.length_append,←Nat.add_assoc,hv,hu]
  have abc := DecimalExchange.join ab (by rw [clock]; exact best.1)
    (fun x m y n e => non x m (OuterReserveIdeal.downward _ _ e (best.2.1 y n)))
  refine ⟨abc,fun _ _ => trivial,?_⟩
  have big : 2^999 ≤ W r :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 999≤1000))
      (Nat.le_trans OuterHistory.funded (MultiOrder.funded r))
  rw [List.length_append,best.2.2,GlobalComb.exchange _ big]
  unfold u at clock ⊢
  rw [Nat.add_left_cancel clock]

/-- Conversely, choosing these blocks independently always produces
a legal optimum. The first colour is arbitrary. -/
theorem assemble {p : List (TreeResearch.Tree (r+2))} {rest : List (Tree 1)}
    (d : Fin (r+3)) (h : Divided r p rest) :
    TreeLegal 1 (play d p rest) ∧ (play d p rest).length = TREE (r+3) := by
  have tail := oneColour h
  let D := designated r
  have leg : TreeLegal (W r) (rest.map (MultiOrder.mono D)) :=
    TreeResearch.transfer (MultiOrder.mono D) (fun e => (MultiOrder.monoOrder D _ _).mp e)
      (fun _ => Nat.le_refl _) tail.1
  constructor
  · apply (OpeningEquivalence.firstColour d _).mpr
    refine ⟨_,DecimalExchange.join h.1.1 (by rw [h.2.1]; exact leg) ?_,rfl⟩
    intro x m y n e
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp n
    exact h.1.2.1 x m (MultiOrder.ideal _ _ _ e (fun _ => rfl))
  rw [FriedmanOrderBridge.TREE_eq_native]
  simp only [play,List.length_cons,List.length_map,List.length_append]
  have eq := MultiGlobal.global r
  have := h.2.1
  have := tail.2.2
  omega

#print axioms all
#print axioms three
#print axioms assemble
end TreeThree.Phase
