import TreeThree.Bound

/-! A noncomb can hold many independent combs. A three-leaf star at the
end of a binary list makes every comparison at fixed list length
coordinatewise. We restart the tail construction for each successive
head, spending one unit of the accumulated time to pay for head growth. -/
namespace Amplify
open NativeBranches NativeComb CompilerMarkers TreeResearch
open TreeThree.Bound
open CombLevels (Word letters)
open CombReplay (tower)

def series (g : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, t => g t + series g k (t + g t - 1)

def count (x : Nat) := ack (x+5) (x+3) - (x+4)

def length : Nat → Nat → Nat
  | 0, _ => 1
  | d+1, t => series (length d) (count (t/6)) (t - 3*(t/6))

theorem positive (d t : Nat) : 0 < length d t := by
  induction d generalizing t with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    rw [length]
    have ne : 0 < count (t/6) := by
      have := ack_double (m:=t/6+5) (by omega) (t/6+3)
      unfold count; omega
    cases e : count (t/6) with
    | zero => omega
    | succ k =>
      rw [series]
      have := ih (t-3*(t/6)); omega

def data (w : Word) := NativeComb.tree (letters w)
def encode (xs : List Word) := listCode (marker 3 1) (xs.map data)
def cost (xs : List Word) := (encode xs).nodes.length
def R (xs ys : List Word) := Enters (encode xs) (encode ys)
abbrev Runs := Legal R cost
def width (d : Nat) (xs : List (List Word)) := ∀ x ∈ xs, x.length = d

theorem plus (x : Word) (xs : List Word) :
    cost (x::xs) = 1 + (CombLevels.tree x).n + cost xs :=
  sizePair _ _

theorem safe (xs : List Word) : ∀ y ∈ xs.map data, ¬ Enters (marker 3 1) y := by
  intro y hy
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
  exact OuterReserveObstruction.avoidsStar _

theorem subLen {xs ys : List Mono} (h : NativeWQO.Sub Enters xs ys) :
    xs.length ≤ ys.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | skip _ ih => exact Nat.le.step ih
  | take _ _ ih => exact Nat.succ_le_succ ih

theorem reflect {x y : Word} {a b : List Word} (h : a.length = b.length)
    (e : R (x::a) (y::b)) :
    Nonempty (Embedding (CombLevels.tree x) (CombLevels.tree y)) ∧ R a b := by
  rcases (pairLaw ..).mp e with ⟨ok,t⟩|⟨_,bad⟩|bad|bad
  · exact ⟨(NativeBranches.exact ..).mp ok,t⟩
  · exact (OuterReserveObstruction.avoidsStar (letters y)
      (compose (containsBar _ (a.map data)) bad)).elim
  · exact (OuterReserveObstruction.avoidsStar (letters y)
      (compose (containsBar (marker 3 1) ((x::a).map data)) bad)).elim
  · have le := subLen (listReflect (marker 3 1) ((x::a).map data) (b.map data) (safe b) bad)
    simp only [List.length_map,List.length_cons] at le; omega

theorem block {d k l : Nat} {xs : List (List Word)} {x : Word}
    (ok : Runs k xs) (wd : width d xs) (fit : (CombLevels.tree x).n ≤ l) :
    Runs (l+1+k) (xs.map (List.cons x)) := by
  induction xs generalizing k with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨sz,bad,rest⟩ := ok
    refine ⟨by rw [plus]; omega,?_,?_⟩
    · intro y hy cmp
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      exact bad b hb (reflect ((wd a (by simp)).trans
        (wd b (List.mem_cons_of_mem _ hb)).symm) cmp).2
    · rw [Nat.add_assoc]
      exact ih rest (fun b hb => wd b (List.mem_cons_of_mem _ hb))

def Plan (d : Nat) (g : Nat → Nat) := ∀ t, ∃ xs, Runs (4+12*d+t) xs ∧
  width d xs ∧ xs.length = g t

theorem combine {d : Nat} {g : Nat → Nat} (plan : Plan d g) (pos : ∀ t, 0 < g t)
    {k : Nat} {heads : List Word} (good : TreeLegal k (heads.map CombLevels.tree)) (t : Nat) :
    ∃ xs, Runs (k+1+(4+12*d+t)) xs ∧ width (d+1) xs ∧
      xs.length = series g heads.length t ∧
      ∀ x ∈ xs, ∃ a ∈ heads, ∃ b : List Word, x = a::b := by
  induction heads generalizing t k with
  | nil => exact ⟨[],trivial,by simp [width],rfl,by simp⟩
  | cons x heads ih =>
    obtain ⟨fit,bad,rest⟩ := good
    obtain ⟨xs,ok,wd,len⟩ := plan t
    obtain ⟨ys,ok',wd',len',head⟩ := ih rest (t+g t-1)
    have l := pos t
    refine ⟨xs.map (List.cons x) ++ ys,
      DecimalExchange.join (block ok wd fit) ?_ ?_,?_,?_,?_⟩
    · rw [List.length_map,len,show k+1+(4+12*d+t)+g t =
        k+1+1+(4+12*d+(t+g t-1)) by omega]
      exact ok'
    · intro a ha b hb cmp
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,b,rfl⟩ := head b hb
      have e := wd' _ hb
      rw [List.length_cons] at e
      exact bad _ (List.mem_map_of_mem hy) (reflect (by have := wd a hmem; omega) cmp).1
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
        rw [List.length_cons,wd b hb]
      · exact wd' a ha
    · rw [List.length_append,List.length_map,len,len',List.length_cons,series]
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
        exact ⟨x,by simp,b,rfl⟩
      · obtain ⟨y,hy,b,rfl⟩ := head a ha
        exact ⟨y,List.mem_cons_of_mem _ hy,b,rfl⟩

theorem construct (d : Nat) : Plan d (length d) := by
  induction d with
  | zero =>
    intro t
    exact ⟨[[]],⟨by change 4 ≤ 4+12*0+t; omega,by simp,trivial⟩,by simp [width],rfl⟩
  | succ d ih =>
    intro t
    let x := t/6
    obtain ⟨heads,ok,_,n⟩ := words (x+3) (x+3)
    obtain ⟨xs,h,w,e,_⟩ := combine ih (positive d) ok (t-3*x)
    have l : heads.length = count x := by unfold count; rw [show x+5=x+3+2 by omega]; omega
    rw [l] at e
    exact ⟨xs,relax h (by unfold x; omega),w,e⟩


noncomputable def output (x : List Word) := real (encode x)

theorem outside (x : List Word) : OuterAbsorption.Noncomb (output x) := by
  intro h
  apply (OuterReserveObstruction.fullClean h).1
  exact BinaryNative.whole.mpr ((NativeBranches.exact ..).mp
    (containsBar (marker 3 1) (x.map data)))

theorem gain (r d t : Nat) (fit : 4+12*d+t ≤ MultiOrder.W r) :
    MultiOrder.W r + length d t ≤ TREEn.u r := by
  obtain ⟨xs,h,_,len⟩ := construct d t
  have play : TreeLegal (MultiOrder.W r) (xs.map output) :=
    TreeResearch.transfer output (fun e => (NativeBranches.exact ..).mpr e)
      (fun _ => Nat.le_refl _) (relax h fit)
  have cap := (GlobalExchange.peakSpec (MultiOrder.W r) OuterAbsorption.Noncomb).2 _ play (by
    intro T hT
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hT
    exact outside a)
  rw [List.length_map,len] at cap
  exact Nat.add_le_add_left cap _

def depth (t : Nat) := (t-1)/13
def bound (t : Nat) := t+3+length (depth t) (depth t)

theorem general (r n : Nat) (hn : 1 ≤ n) (cash : n+3 ≤ MultiOrder.W r) :
    bound n ≤ TREEn.u r := by
  have fit : 4+12*depth n+depth n ≤ MultiOrder.W r := by unfold depth; omega
  exact Nat.le_trans (Nat.add_le_add_right cash _) (gain r _ _ fit)

theorem amplified (r : Nat) : bound (tower 250) ≤ TREEn.u r :=
  general r _ (Nat.le_trans (by decide : 1 ≤ 250+2) (TowerResidues.grow 250)) (MultiOrder.large r)

#print axioms amplified
end Amplify
