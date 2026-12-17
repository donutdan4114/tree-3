import NativeChartExtraction
import CombLevels

namespace NativeChartBounds
open StandardTree NativeChildren BinarySpine NativeCharts ChartBranches NativeChartExtraction
open BinaryNative (top)
open NativeBranches (real Enters)
open NativeComb (Mono leaf)
open SortedFans (Ideal cherry path3)

def dense (d : Nat) := NativeComb.tree (List.replicate d true)

theorem fullBelow {T : TreeResearch.Tree 1} (comb : CombLevels.Full T) {v : Nat} (fits : T.n≤v) :
    Below (top T) (top (real (dense v))) := by
  obtain ⟨letters,sz,into,_⟩ := (CombLevels.allWords _).mp comb
  have length (w : List Bool) : w.length≤(w.map NativeComb.arity).sum := by
    induction w with
    | nil => simp
    | cons a w ih =>
      cases a <;> simp [NativeComb.arity] <;> omega
  have len : letters.length≤v := by
    have l := length letters
    change T.n=(NativeComb.tree letters).nodes.length at sz
    rw [NativeComb.sizeTree] at sz; omega
  have pad (j : Nat) (xs : List Bool) (room : xs.length≤j) : Enters (NativeComb.tree xs) (dense j) := by
    induction j generalizing xs with
    | zero => have : xs=[] := List.length_eq_zero_iff.mp (by omega); subst xs; exact NativeComb.ident _
    | succ j ih =>
      cases xs with
      | nil => exact NativeComb.leafAt _
      | cons a xs =>
        rw [dense,List.replicate_succ]
        apply (NativeComb.step ..).mpr; left
        exact ⟨by cases a <;> decide,ih xs (by simp at room; omega)⟩
  exact NativeGraft.comp (BinaryNative.whole.mpr into) (BinaryNative.whole.mpr ((NativeBranches.exact ..).mp (pad v letters len)))

theorem forkAt (p : TreePoint) (i j : Branch p) (ne : i≠j) {T : Mono}
    (main : Below (top (real T)) (pointAt p i)) : Below (top (real (NativeComb.push true T))) p := by
  let choose (k : Fin 2) := if k.val=0 then i else j
  apply NativeGraft.assign (ks:=NativeComb.arms true T) (Subsingleton.elim _ _) choose
  · intro a b eq; apply Fin.ext
    have ax : a.val<2 := a.isLt; have bx : b.val<2 := b.isLt
    by_cases x : a.val=0 <;> by_cases y : b.val=0 <;> simp_all [choose] <;> omega
  · intro k; unfold NativeComb.arms; by_cases z : k.val=0
    · simpa [z,choose] using main
    · simpa [z,choose] using (leafIn (pointAt p j))

theorem another (p : TreePoint) (i : Branch p) (multi : 2≤(branches p).length) : ∃j : Branch p, i≠j := by
  let a : Fin (branches p).length := ⟨0,by omega⟩
  let b : Fin (branches p).length := ⟨1,by omega⟩
  have ab : ((branches p).get a)≠(branches p).get b :=
    fun eq => (by decide : (0:Nat)≠1) (congrArg Fin.val (getInj (branchesNodup p) eq))
  by_cases eq : i=(branches p).get a
  · exact ⟨_,eq ▸ ab⟩
  · exact ⟨_,eq⟩

private theorem findLarge {d a : Nat} (xs : List Nat) (small : a≤d) (large : d<xs.foldl max a) :
    ∃x∈xs, d<x := by
  induction xs generalizing a with
  | nil => simp at large; omega
  | cons x xs ih =>
    by_cases le : x≤d
    · obtain ⟨y,hy,lt⟩ := ih (Nat.max_le.mpr ⟨small,le⟩) large
      exact ⟨y,List.mem_cons_of_mem _ hy,lt⟩
    · exact ⟨x,by simp,by omega⟩

theorem denseIn (p : TreePoint) (d : Nat) (lt : d<height (describe p)) : Below (top (real (dense d))) p := by
  rw [describe] at lt
  split at lt
  · rename_i i eq
    rw [heightRaise] at lt
    exact NativeGraft.comp (denseIn (pointAt p i) d lt) (region p _ i.property.1)
  · rename_i nonun
    cases d with
    | zero => exact leafIn _
    | succ d =>
      rw [height] at lt
      obtain ⟨n,hn,large⟩ := findLarge _ (Nat.zero_le d) (by omega :
        d<(((exceptional p).map (fun j => describe (pointAt p j))).map height).foldl max 0)
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hn
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
      have positive := List.length_pos_of_mem (inBranches p i)
      have many : 2≤(branches p).length := by
        apply Nat.le_of_not_gt; intro bad
        obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp (show (branches p).length=1 by omega)
        exact nonun j hj
      obtain ⟨j,ne⟩ := another p i many
      rw [dense,List.replicate_succ]
      exact forkAt p i j ne (denseIn (pointAt p i) d large)
termination_by mass p
decreasing_by all_goals apply smaller

theorem heightBound {cut : TreeResearch.Tree 1} (comb : CombLevels.Full cut) {v : Nat} (fee : cut.n≤v)
    (p : TreePoint) (survives : ¬Below (top cut) p) : height (describe p)≤v :=
  Nat.le_of_not_gt (fun ht => survives (NativeGraft.comp (fullBelow comb fee) (denseIn p v ht)))

def Degree (b : Nat) : Form → Prop
  | .node _ _ _ kids => kids.length≤b ∧ ∀f∈kids, Degree b f

theorem degreeNative (p : TreePoint) {v : Nat} {c r : TreeResearch.Tree 1}
    (cf : c.n≤v) (rf : r.n≤v) (ci : Ideal cherry c) (ri : Ideal path3 r)
    (ca : ¬Below (top c) p) (ra : ¬Below (top r) p) : Degree (2*v) (describe p) := by
  have step (i : Branch p) : Degree (2*v) (describe (pointAt p i)) :=
    degreeNative (pointAt p i) cf rf ci ri (fun e => ca (NativeGraft.comp e (region p _ i.property.1)))
      (fun e => ra (NativeGraft.comp e (region p _ i.property.1)))
  rw [describe]; split
  · rename_i i _
    have eq (f : Form) : Degree (2*v) (raise f)↔Degree (2*v) f := by cases f <;> simp only [Degree,raise]
    exact (eq _).mpr (step i)
  · rw [Degree]
    refine ⟨by rw [List.length_map]; exact Nat.le_of_lt (exceptionalBound p c r cf rf ci ri ca ra),?_⟩
    intro f h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact step _
termination_by mass p
decreasing_by apply smaller

private theorem foldLower (xs : List Nat) (a : Nat) : a≤xs.foldl max a ∧ ∀x∈xs,x≤xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have k := ih (max a x)
    exact ⟨Nat.le_trans (Nat.le_max_left ..) k.1,fun y hy => by
      rcases List.mem_cons.mp hy with rfl|mem
      · exact Nat.le_trans (Nat.le_max_right ..) k.1
      · exact k.2 y mem⟩

theorem capacity (f : Form) {b h : Nat} (arity : Degree b f) (depth : height f≤h) : size f≤(b+1)^h := by
  cases f with
  | node k l e kids =>
    rw [height] at depth; rw [size]; rw [Degree] at arity
    cases h with
    | zero => omega
    | succ h =>
      have each (g) (mem : g∈kids) : size g≤(b+1)^h := by
        apply capacity _ (arity.2 _ mem)
        have m := (foldLower (kids.map height) 0).2 _ (List.mem_map.mpr ⟨_,mem,rfl⟩); omega
      have sum (xs : List Form) (all : ∀g∈xs, size g≤(b+1)^h) :
          (xs.map size).sum≤xs.length*(b+1)^h := by
        induction xs with
        | nil => simp
        | cons x xs ih =>
          have head := all x (by simp)
          have tail := ih (fun y hy => all y (List.mem_cons_of_mem _ hy))
          simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega
      have count := Nat.le_trans (sum kids each) (Nat.mul_le_mul_right _ arity.1)
      have one : 0<(b+1)^h := Nat.pow_pos (by omega)
      rw [Nat.pow_succ,Nat.mul_comm _ (b+1),Nat.succ_mul]; omega
termination_by h

#print axioms fullBelow
#print axioms heightBound
#print axioms degreeNative
#print axioms capacity
end NativeChartBounds
