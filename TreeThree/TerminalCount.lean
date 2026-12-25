import TreeThree.TerminalEighthRows

/-! The part of the upper remainder containing a component below T
is exactly the T row. Cancelling the two fixed components identifies
its optimum with the corresponding one-tree optimum. -/
noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch GlobalExchange
open ProfileTrees (E)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open UnaryWarm (bSize cost3)
open TrioNext (Opt)
variable {n s : Nat} {A T U V : Tree 1} {x : Trio} {xs : List Trio}

def Family (n : Nat) (A T V : Tree 1) :=
  Big (n+1) V ∧ ¬ E (spike n) V ∧ Larger n A T V

theorem exactSlot (hn : 5 ≤ n) (tf : Free n T) (miss : ¬ E A T)
    (h : TopTail n A T x) (r : Reach n T x) :
    ∃ V, Both x (row (n+1) T V) ∧ Family n A T V := by
  obtain ⟨W,V,g,w,v,f,_,hit,no,l⟩ := h.view hn
  obtain ⟨D,Z,k,d,z,e⟩ := r
  have move {C P} (u : Both x (row (n+1) C P)) (a : E C T) (b : E T C) :
      Both x (row (n+1) T P) :=
    ⟨TrioNext.law.trans u.1 (MixOrder.vec (ProfileTrees.law.refl _) a (ProfileTrees.law.refl _)),
      TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) b (ProfileTrees.law.refl _)) u.2⟩
  rcases PairStart.compare (by omega : 6 ≤ n+1) d z (TrioNext.law.trans g.2 k.1) with u|u
  · exact ⟨V,move g (ProfileTrees.law.trans u.1 e) hit,v,no,l⟩
  have vt := ProfileTrees.law.trans u.2 e
  have tv : E T V := by
    rcases l with (m|m|m)|m
    · exact (no m).elim
    · exact (tf.2 (ProfileTrees.law.trans m vt)).elim
    · exact (miss (ProfileTrees.law.trans m vt)).elim
    exact m
  exact ⟨W,move (Inside.swap g) vt tv,w,f.1,.inr hit⟩

private theorem terminalDecode (hn : 5 ≤ n) (tf : Free n T) (miss : ¬ E A T)
    (fit : n+4+T.n ≤ s) (p : Play s xs)
    (all : ∀ x ∈ xs, TopTail n A T x ∧ Reach n T x) :
    xs.length ≤ peak (s-(n+4+T.n)) (Family n A T) := by
  classical
  let f (x : Trio) := if h : TopTail n A T x ∧ Reach n T x then
    (exactSlot hn tf miss h.1 h.2).choose else T
  have spec {x} (h : TopTail n A T x ∧ Reach n T x) :
      Both x (row (n+1) T (f x)) ∧ Family n A T (f x) := by
    rw [show f x = _ from dif_pos h]
    exact (exactSlot hn tf miss h.1 h.2).choose_spec
  have decoded : TreeLegal (s-(n+4+T.n)) (xs.map f) ∧
      ∀ V ∈ xs.map f, Family n A T V := by
    induction xs generalizing s with
    | nil => exact ⟨trivial,by simp⟩
    | cons x xs ih =>
      obtain ⟨g,v⟩ := spec (all x (.head _))
      have cap := (TrioNext.mono g.2).trans p.1
      rw [row,cost3,bSize] at cap
      obtain ⟨q,a⟩ := ih (s:=s+1) (by omega) p.2.2 (fun y m => all y (.tail _ m))
      rw [show s+1-(n+4+T.n) = s-(n+4+T.n)+1 by omega] at q
      rw [List.map_cons]
      refine ⟨⟨by omega,?_,q⟩,List.forall_mem_cons.mpr ⟨v,a⟩⟩
      intro V m e
      obtain ⟨y,b,rfl⟩ := List.mem_map.mp m
      exact p.2.1 y b (TrioNext.law.trans g.1
        (TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) (ProfileTrees.law.refl _) e)
          (spec (all y (.tail _ b))).1.2))
  have bound := (peakSpec ..).2 _ decoded.1 decoded.2
  rwa [List.length_map] at bound

theorem terminalRowLength (hn : 5 ≤ n) (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T)
    (fit : n+4+T.n ≤ s) (o : Opt s (fun x => TopTail n A T x ∧ Reach n T x) xs) :
    xs.length = peak (s-(n+4+T.n)) (Family n A T) := by
  apply Nat.le_antisymm (terminalDecode hn tf miss fit o.1 o.2.1)
  obtain ⟨us,p,all,len⟩ := (peakSpec (s-(n+4+T.n)) (Family n A T)).1
  have play : Play s (us.map (row (n+1) T)) := by
    refine StarWarm.mapped (f:=row (n+1) T) (i:=n+4+T.n)
      (fun e => upperCancel e) ?_ p (by omega)
    intro V
    rw [row,cost3,bSize]
    omega
  have bound := o.2.2 _ play (by
    intro x m
    obtain ⟨V,b,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,no,l⟩ := all V b
    exact ⟨topTailFixed hn t tf miss v no l,T,V,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,
      t,v,ProfileTrees.law.refl _⟩)
  rwa [List.length_map,len] at bound

#print axioms exactSlot
#print axioms terminalRowLength
end TreeThree.AfterSpike
end
