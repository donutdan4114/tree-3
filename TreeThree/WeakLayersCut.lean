import TreeThree.WeakLayersBase
import NativeSheets

/-! Charging deleted points before a replay. The finite strip has
one row of length e followed by a strip of width e-1, stopping at
the optional row cutoff. -/
namespace TreeThree.WeakLayers
open TreeResearch

variable {d l b e i r t a c : Nat} {k : Option Nat} {xs : List Move}


def lim (k : Option Nat) (b : Nat) : Nat :=
  match k with
  | none => b
  | some n => min b n

theorem lim_le (k : Option Nat) (b : Nat) : lim k b ≤ b := by
  cases k <;> simp [lim] <;> omega

theorem under (h : i < b) (r : restricted k i) : i < lim k b := by
  cases k <;> simp [lim,restricted] at * <;> omega

theorem inside (h : restricted k i) : i < lim k (i+1) :=
  under (Nat.lt_succ_self _) h

def strip (k : Option Nat) (b : Nat) : Nat → Nat
  | 0 => 0
  | e+1 => if b < lim k (b+1) then e+1 + strip k (b+1) e else 0

def points (a : Nat) (k : Option Nat) (b : Nat) : Nat → List Move
  | 0 => []
  | e+1 => if b < lim k (b+1) then
      (List.range (e+1)).map (fun j => .point (a,b,b+j)) ++ points a k (b+1) e
    else []

theorem count (a : Nat) (k : Option Nat) (b e : Nat) :
    (points a k b e).length = strip k b e := by
  induction e generalizing b with
  | zero => rfl
  | succ e ih =>
    rw [points,strip]
    split
    · rw [List.length_append,List.length_map,List.length_range,ih]
    rfl

theorem inPoints (a : Nat) (cut : restricted k i) (lo : b ≤ i) (ord : i ≤ c)
    (lt : c < b + e) : Move.point (a,i,c) ∈ points a k b e := by
  induction e generalizing b with
  | zero => omega
  | succ e ih =>
    have yes : b < lim k (b+1) := inside (by
      cases k <;> simp [restricted] at * <;> omega)
    rw [points,if_pos yes,List.mem_append]
    rcases Nat.eq_or_lt_of_le lo with rfl|less
    · exact .inl (List.mem_map.mpr ⟨c-b,List.mem_range.mpr (by omega),by
        simp only [Nat.add_sub_of_le ord]⟩)
    exact .inr (ih (by omega) (by omega))

theorem distinct (h : Legal below cost d xs) : xs.Nodup := by
  induction xs generalizing d with
  | nil => exact .nil
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨fun m => h.2.1 x m ?_,ih h.2.2⟩
    cases x <;> simp [below,Sorted.below]

private theorem filtered (keep : Move → Bool) (xs : List Move) :
    (xs.filter keep).length + (xs.filter fun x => !(keep x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : keep x <;> simp [List.filter_cons,h] <;> omega

theorem remove (h : Legal below cost d xs) (keep : Move → Bool) (bad : List Move)
    (deleted : ∀ x ∈ xs, keep x = false → x ∈ bad) (limit : bad.length ≤ e) :
    ∃ ys, Legal below cost (d+e) ys ∧ xs.length ≤ ys.length+e ∧
      ∀ x ∈ ys, x ∈ xs ∧ keep x = true := by
  have num : (xs.filter fun x => !(keep x)).length ≤ e := by
    refine Nat.le_trans (NativeChildren.count (List.Pairwise.filter _ (distinct h)) ?_) limit
    intro x m
    obtain ⟨mem,no⟩ := List.mem_filter.mp m
    exact deleted x mem (by simpa using no)
  have len := filtered keep xs
  exact ⟨_,relax (DecimalExchange.insidePlay _ _ keep h) (Nat.add_le_add_left num _),
    by omega,fun _ m => List.mem_filter.mp m⟩

def packLine (b : Nat) (k : Option Nat) : Move → NativeSheets.Tag
  | .point (a,i,c) => .line (if a=0 then i else b+i) c
  | .line j s => .line (b+lim k b+j) s

def Narrow (b : Nat) : Move → Prop
  | .point (_,i,_) => i < b
  | .line _ _ => True

private theorem rank (x : Move) : NativeSheets.weight (packLine b k x) ≤ cost x := by
  rcases x with ⟨a,i,c⟩ | ⟨j,s⟩ <;>
    simp only [packLine,cost,Sorted.cost,NativeSheets.weight] <;> omega

private theorem slots {x : Move} (ok : allowed l x) (cutoff : cut k x)
    (small : Narrow b x) : NativeSheets.Within 0 (b+lim k b+l) (packLine b k x) := by
  cases x with
  | line i s =>
    change i < l at ok
    change b+lim k b+i < _
    omega
  | point x =>
    obtain ⟨a,i,c⟩ := x
    have one : a ≤ 1 := ok.2
    change i < b at small
    change a=1 → restricted k i at cutoff
    change (if a=0 then i else b+i) < _
    split
    · omega
    have := under small (cutoff (by omega))
    omega

private theorem lineEq {x y : Move}
    (p : allowed l x) (q : allowed l y) (cp : cut k x) (sp : Narrow b x)
    (cq : cut k y) (sq : Narrow b y)
    (cmp : NativeSheets.below (packLine b k x) (packLine b k y)) : below x y := by
  have sep {u i j : Nat} (a : allowed l (.point (u,i,j))) (c : cut k (.point (u,i,j)))
      (s : Narrow b (.point (u,i,j))) :
      u ≤ 1 ∧ i < b ∧ (if u=0 then i else b+i) < b+lim k b := by
    have hi : u ≤ 1 := a.2
    change i < b at s
    refine ⟨hi,s,?_⟩
    split
    · omega
    have := under s (c (by omega))
    omega
  cases x with
  | line i r =>
    cases y with
    | line j s =>
      simp only [packLine,NativeSheets.below,below] at cmp ⊢
      omega
    | point y =>
      obtain ⟨u,j,z⟩ := y
      have := sep q cq sq
      simp only [packLine,NativeSheets.below] at cmp
      omega
  | point x =>
    obtain ⟨u,i,z⟩ := x
    have hx := sep p cp sp
    cases y with
    | line j s =>
      simp only [packLine,NativeSheets.below] at cmp
      omega
    | point y =>
      obtain ⟨v,j,r⟩ := y
      have hy := sep q cq sq
      simp only [packLine,NativeSheets.below,below,Sorted.below] at cmp ⊢
      split at cmp <;> split at cmp <;> omega

theorem lines (h : Rows d k l xs) (small : ∀ x ∈ xs, Narrow b x) :
    d+xs.length+1 ≤ (d+1)*2^(b+lim k b+l) := by
  have post : NativeSheets.Play d (xs.map (packLine b k)) := by
    induction xs generalizing d with
    | nil => trivial
    | cons x xs ih =>
      refine ⟨Nat.le_trans (rank x) h.1.1.1,?_,ih ⟨⟨h.1.1.2.2,fun _ m =>
        h.1.2 _ (.tail _ m)⟩,fun _ m => h.2 _ (.tail _ m)⟩ (fun _ m => small _ (.tail _ m))⟩
      intro y m cmp
      obtain ⟨z,n,rfl⟩ := List.mem_map.mp m
      exact h.1.1.2.1 z n (lineEq (h.1.2 x (.head _)) (h.1.2 z (.tail _ n)) (h.2 x (.head _))
        (small x (.head _)) (h.2 z (.tail _ n)) (small z (.tail _ n)) cmp)
  have endp := NativeSheets.lineBound (b+lim k b+l) d _ post (by
    intro y m
    obtain ⟨z,n,rfl⟩ := List.mem_map.mp m
    exact slots (h.1.2 z n) (h.2 z n) (small z n))
  rwa [List.length_map] at endp

#print axioms lines
end TreeThree.WeakLayers
