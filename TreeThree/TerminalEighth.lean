import TreeThree.TerminalEighthRows

noncomputable section
namespace TreeThree.AfterSpike
open TreeResearch
open ProfileTrees (E)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open PairStart (Big row)
open StrictSeeds (spike)
open Inside (m0 markerSizes)
open StarWarm (leaves noSmall)
open UnaryWarm (bSize cost3)
open MixPair (pack packSize)
open TrioNext (Opt)
variable {n s : Nat} {A T U V W X Y : Tree 1} {x y z : Trio} {xs : List Trio}

variable {G : Tree 1}

def TopSource (n : Nat) (G : Tree 1) (x : Trio) :=
  ∃ U V, Both x (row (n+1) U V) ∧ Big (n+1) U ∧ Big (n+1) V ∧
    ¬ E (spike n) U ∧ ¬ E (spike n) V ∧ ¬ E G U ∧ ¬ E G V

def TopImage (n : Nat) (T G : Tree 1) (x y : Trio) :=
  ∃ U V, Both x (row (n+1) U V) ∧ Big (n+1) U ∧ Big (n+1) V ∧
    ¬ E (spike n) U ∧ ¬ E (spike n) V ∧ ¬ E G U ∧ ¬ E G V ∧
    y = row (n+1) T (pack G U V)

theorem TopTail.source (m : TopTail n A T x) (hn : 5 ≤ n)
    (hit : E (m0 n) G) (no : Ban n G T x) : TopSource n G x := by
  obtain ⟨U,V,h,u,v,f,_,l,r,_⟩ := m.view hn
  exact ⟨_,_,h,u,v,f.1,r,fun e => f.2 (ProfileTrees.law.trans hit e),
    fun e => no (TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) e l) (Inside.swap h).2)⟩

theorem TopImage.info (h : TopImage n T G x y) (hn : 5 ≤ n)
    (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T)
    (g : Big (n+1) G) (no : ¬ E (spike n) G) (hit : E (m0 n) G) :
    TopTail n A T y ∧ ∃ V, y = row (n+1) T V ∧ Big (n+1) V ∧ E G V := by
  obtain ⟨U,V,_,u,v,a,b,_,_,rfl⟩ := h
  obtain ⟨p,m⟩ := upperPacket hn t tf miss g no hit u v a b
  refine ⟨⟨m,?_⟩,_,rfl,p,RayShape.child ![G,U,V] 0⟩
  intro e
  exact (PairStart.compare (by omega) t p e).elim (fun q => miss q.1) (fun q => miss q.2)

theorem TopImage.back (h : TopImage n T G x y) {u v : Trio}
    (k : TopImage n T G u v) (e : Match y v) : Match x u := by
  obtain ⟨_,_,g,_,_,_,_,_,_,rfl⟩ := h
  obtain ⟨_,_,f,_,_,_,_,a,b,rfl⟩ := k
  exact TrioNext.law.trans g.1 (TrioNext.law.trans
    (MixOrder.either (ProfileTrees.law.refl _) (MixPair.reflect a b (upperCancel e))) f.2)

/-- Retain the length, paying once for a fixed T and a common marker
whose presence in a replay packet forces the old unordered comparison. -/
theorem replayTop (T : Tree 1) (p : Play s xs) (m : ∀ x ∈ xs, TopSource n G x) :
    ∃ ys, Play (s+(T.n+1+G.n)) ys ∧ ys.length = xs.length ∧
      ∀ y ∈ ys, ∃ x ∈ xs, TopImage n T G x y := by
  induction xs generalizing s with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨U,V,h,u,v,a,b,c,d⟩ := m _ (.head _)
    have f : TopImage n T G x (row (n+1) T (pack G U V)) :=
      ⟨_,_,h,u,v,a,b,c,d,rfl⟩
    obtain ⟨ys,q,l,k⟩ := ih p.2.2 (fun y j => m y (.tail _ j))
    rw [show s+1+(T.n+1+G.n) = s+(T.n+1+G.n)+1 by omega] at q
    refine ⟨row (n+1) T (pack G U V)::ys,⟨?_,?_,q⟩,by simp [l],?_⟩
    · have price := p.1
      rw [h.price] at price
      rw [row,cost3,packSize]
      omega
    · intro z j e
      obtain ⟨w,i,g⟩ := k _ j
      exact p.2.1 _ i (f.back g e)
    intro z j
    rcases List.mem_cons.mp j with rfl|j
    · exact ⟨_,.head _,f⟩
    obtain ⟨w,i,g⟩ := k _ j
    exact ⟨_,.tail _ i,g⟩

/-- Two incomparable covers suffice to rule out a rival term (P,T),
including the case P = m0. The chosen W need not be one of the two
covers used to prove this exclusion. -/
theorem eighthPair (eq : n+1 = leaves-1)
    (a : Big (n+1) A) (af : Free n A) (an : A.n = n+8)
    (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) (tn : T.n = n+10)
    (xx : Big (n+1) X ∧ Free n X ∧ ¬ E A X ∧ E T X ∧ X.n = n+11)
    (yy : Big (n+1) Y ∧ Free n Y ∧ ¬ E A Y ∧ E T Y ∧ Y.n = n+11)
    (no : ¬ E X Y) (o : Opt (3*(n+4)+9) (TopTail n A T) (x::xs)) :
    ∃ W, Both x (row (n+1) (m0 n) W) ∧ Big (n+1) W ∧
      Free n W ∧ ¬ E A W ∧ E T W ∧ W.n = n+11 := by
  have prior : Big (n+1) A ∧ Free n A ∧ A.n = n+8 := ⟨a,af,an⟩
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  rcases eighthOptions hn prior.2.2 tn (o.2.1 _ (.head _)) o.1.1 with done|⟨G,h,g,avoid,hit,bound⟩
  · exact done
  obtain ⟨ws,p,len,r⟩ := eighthSupply hn t tf tn xx yy no
  have src (u) (i : u ∈ xs) : TopSource n G u :=
    (o.2.1 _ (.tail _ i)).source hn hit
      (fun e => o.1.2.1 _ i (TrioNext.law.trans h.1 e))
  obtain ⟨ys,q,l,k⟩ := replayTop T o.1.2.2 src
  have good (u) (i : u ∈ ys) :
      TopTail n A T u ∧ ∃ V, u = row (n+1) T V ∧ Big (n+1) V ∧ E G V := by
    obtain ⟨_,_,f⟩ := k u i
    exact f.info hn t tf miss g avoid hit
  have enough := reserveSize eq
  have play : Play (3*(n+4)+9) (ws ++ ys) := by
    refine DecimalExchange.join p (TreeResearch.relax q (by omega)) ?_
    intro w i u j
    obtain ⟨V,rfl,v,_⟩ := (good u j).2
    exact (r w i).2 V v
  have le := o.2.2 _ play (List.forall_mem_append.mpr
    ⟨fun w i => (r w i).1,fun z j => (good z j).1⟩)
  rw [List.length_append,List.length_cons] at le
  omega

#print axioms TopTail.source
#print axioms TopImage.info
#print axioms TopImage.back
#print axioms replayTop
#print axioms eighthPair
end TreeThree.AfterSpike
end
