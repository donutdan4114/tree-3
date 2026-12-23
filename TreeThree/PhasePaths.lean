import TreeThree.PhaseAll

/-! At the one-fork start z, the next cut is turn 2^(z−1).
There are exactly 2^(z−1) paths, down to a single vertex. -/
namespace TreeThree.Phase
open TreeResearch GlobalExchange
open StandardTree (Permit)
open Fixed (layer)
open Layers (top run step)
open MultiOrder (designated paint)
open FriedmanOrderBridge (TREE)
open TREEn (u)

/-- The positive integers n, n−1, …, 1. -/
def countdown : Nat → List Nat
  | 0 => []
  | n+1 => (n+1) :: countdown n

private theorem pathOrder {x y : Tree 1} (hx : layer 0 x) (hy : layer 0 y)
    (le : x.n ≤ y.n) : Nonempty (Embedding x y) := by
  obtain ⟨⟨i,xs⟩,a,k⟩ := hx
  obtain ⟨⟨j,ys⟩,b,l⟩ := hy
  have := List.length_eq_zero_iff.mp (show xs.length = 0 from k)
  subst xs
  have := List.length_eq_zero_iff.mp (show ys.length = 0 from l)
  subst ys
  have p := (nativeSingle (s:=.path i)).mpr a
  have q := (nativeSingle (s:=.path j)).mpr b
  rw [p.1,q.1,NativeEndgame.cost,NativeEndgame.cost,OneFork.weight,OneFork.weight] at le
  exact FinalLines.comp p.2.1 (FinalLines.comp
    ((NativeEndgame.order (.path i) (.path j)).mpr (Nat.le_of_add_le_add_left le)) q.2.2)

private theorem decreasing {xs : List (Tree 1)} {t : Nat} (ok : TreeLegal t xs)
    (perm : Permit (layer 0) xs) :
    ∀ bound, (∀ x ys, xs = x::ys → x.n ≤ bound) →
      xs.length ≤ bound ∧ (xs.length = bound → xs.map Tree.n = countdown bound) := by
  induction xs generalizing t with
  | nil =>
    intro bound _
    exact ⟨Nat.zero_le _,fun e => by rw [← e]; rfl⟩
  | cons x xs ih =>
    intro bound cap
    have upper := cap x xs rfl
    have pos := x.nonempty
    have tail := ih ok.2.2 (fun y m => perm y (.tail _ m)) (x.n-1) (by
      rintro y ys rfl
      have less : ¬ x.n ≤ y.n :=
        fun e => ok.2.1 y (.head _) (pathOrder (perm _ (.head _)) (perm _ (.tail _ (.head _))) e)
      omega)
    rw [List.length_cons]
    refine ⟨by omega,fun eq => ?_⟩
    rw [show bound = (x.n-1)+1 by omega,countdown,List.map_cons,tail.2 (by omega)]
    rw [show x.n-1+1=x.n by omega]

theorem finalLayer {xs : List (Tree 1)} {t : Nat} (opt : Best t (layer 0) xs) :
    xs.length = t ∧ xs.map Tree.n = countdown t := by
  have len : xs.length = t := by
    have h := Comb.layer 0 t
    rw [←opt.2.2,step] at h
    split at h
    · omega
    split at h
    · omega
    rw [Bound.ack_two] at h
    omega
  refine ⟨len,(decreasing opt.1 opt.2.1 t ?_).2 len⟩
  rintro x ys rfl
  exact opt.1.1

private theorem oneClock {z : Nat} (fit : 4 ≤ z) : step 1 z = 2^(z-1) := by
  unfold step
  rw [if_neg (by omega),if_neg (by omega)]
  change Bound.ack 3 (z-4) + 3 = _
  rw [Bound.ack_three,show z-4+3=z-1 by omega]

/-- This clock is determined by the comb start. -/
noncomputable def z (r : Nat) := start (u r) 1

private theorem terminal {t : Nat} {xs : List (Tree 1)}
    (big : 4096 ≤ t) (h : Schedule t 0 (top t + 1) xs) :
    ∃ a b c, xs = a ++ b ++ c ∧ t + a.length = start t 1 ∧
      Block (start t 1) (layer 1) b ∧ start t 1 + b.length = 2^(start t 1 - 1) ∧
      Block (2^(start t 1 - 1)) (layer 0) c := by
  have eq : top t = (top t - 1) + 1 := by unfold top; omega
  obtain ⟨ab,c,rfl,front,paths⟩ := h
  rw [eq] at front paths
  obtain ⟨a,b,rfl,early,one⟩ := front
  change Block (start t 1) (layer 1) b at one
  have et : t + a.length = start t 1 := early.clock
  have room : 4 ≤ start t 1 := by omega
  have tick := oneClock room
  change Block (step 1 (start t 1)) (layer 0) c at paths
  rw [tick] at paths
  exact ⟨a,b,c,rfl,et,one,by rw [one.1.2.2,Comb.layer,tick],paths⟩

private theorem inverse {q : Nat} (a b : Fin q) (x : Tree q) :
    paint a b (paint a b x) = x := by
  have col : (fun i => MultiOrder.swap a b (MultiOrder.swap a b (x.colour i))) = x.colour :=
    funext (fun i => MultiOrder.swapSwap a b _)
  change OpeningEquivalence.labels x (fun i => MultiOrder.swap a b (MultiOrder.swap a b (x.colour i))) = x
  rw [col]
  rfl

/-- The suffix of the *original* longest history consists of an optimal
one-fork block, then a full descending chain of paths in one fixed colour. -/
theorem last {r : Nat} {xs : List (TreeResearch.Tree (r+3))}
    (legal : TreeLegal 1 xs) (opt : xs.length = TREE (r+3)) :
    ∃ (colour : Fin (r+3)) (p : List (TreeResearch.Tree (r+3))) (b c : List (Tree 1)),
      xs = p ++ (b ++ c).map (MultiOrder.mono colour) ∧ p.length + 1 = z r ∧
      Block (z r) (layer 1) b ∧ z r + b.length = 2^(z r - 1) ∧
      Block (2^(z r - 1)) (layer 0) c ∧ c.length = 2^(z r - 1) ∧
      c.map Tree.n = countdown (2^(z r - 1)) ∧ TREE (r+3)+1 = 2^(z r) := by
  obtain ⟨first,d,ys,s,p,rest,rfl,_,_,eq,_,hp,a,b,comb,rfl,_,_,ha,hb,hc⟩ := all legal opt
  obtain ⟨lead,one,paths,rfl,hd,h1,tick,h0⟩ := terminal (Optimum.large r) hc
  obtain ⟨num,sizes⟩ := finalLayer h0.1
  let D := designated r
  let back (x : TreeResearch.Tree (r+2)) := OpeningEquivalence.includeTree d (paint s D x)
  let colour := DeleteIndex.skip d (MultiOrder.swap s D D)
  let pre := first :: p.map back ++ (a ++ b ++ lead).map (MultiOrder.mono colour)
  have invert : ys.map (OpeningEquivalence.includeTree d) = (ys.map (paint s D)).map back := by
    rw [List.map_map]
    exact List.map_congr_left (fun x _ => by simp only [Function.comp_apply,back,inverse])
  have out : first :: ys.map (OpeningEquivalence.includeTree d) =
      pre ++ (one ++ paths).map (MultiOrder.mono colour) := by
    rw [invert,eq]
    simp only [List.map_append,List.map_map,List.cons_append,pre,List.append_assoc]
    rfl
  have when : pre.length + 1 = z r := by
    simp only [pre,List.length_append,List.length_map,List.length_cons]
    unfold z
    omega
  refine ⟨colour,pre,one,paths,out,when,h1,tick,h0,num,sizes,?_⟩
  rw [out] at opt
  have pos : 1 ≤ z r := by omega
  have power : 2^(z r) = 2^(z r-1) * 2 := by
    rw [←Nat.pow_succ,show (z r-1).succ = z r by omega]
  simp only [List.length_append,List.length_map,List.length_cons,pre] at opt when
  unfold z at *
  omega

#print axioms finalLayer
#print axioms last
end TreeThree.Phase
