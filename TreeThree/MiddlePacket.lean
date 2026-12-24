import TreeThree.MiddlePacketImage

/-! The two kinds of images are separated by how many middle slots take R
and how many have strictly more vertices than R. -/
noncomputable section
namespace TreeThree.MiddlePacket
open TreeResearch
open ProfileTrees (E)
open RayShape (node project child up upIn upSize)
open StarWarm (B J noSmall)
open UnaryWarm (bSize jSize cost3)
open GuardPair (fork left right forkSize)
open MixPair (pack packSize double)
open QuadPhase (Trio Match cost)
open MixOrder (Both)
open ArmReplay (stem stemSize stemIn stemCancel)
open MarkedCut (top mid Product)
open StarTypes (pad)
variable {k s i j : Nat} {C D W T V W' T' V' P Q Z Z' : Tree 1}
  {x y p q : Trio}

theorem Raw.separate (h : Raw k C D x p) (hk : 6 ≤ k) (c : mid k C) (d : mid k D)
    (a : E (R k C) P) (b : E (R k C) Q)
    (l : (R k C).n < P.n) (r : (R k C).n < Q.n) :
    ¬ Match ![B k,P,Q] (pad p i) := by
  intro e
  obtain ⟨_,t,v⟩ := h.arms hk c d i
  have u := ((MarkedCut.order (Btop hk) t v).mp e).2
  cases h with
  | one _ w _ _ m =>
    rcases u with ⟨g,_⟩|⟨_,g⟩
    · exact Hmiss hk w m (ProfileTrees.law.trans a g)
    exact Hmiss hk w m (ProfileTrees.law.trans b g)
  | two =>
    rcases u with ⟨g,_⟩|⟨_,g⟩
    · exact noSmall l g
    exact noSmall r g

theorem Image.separate (h : Image k C D x i p)
    (a : E (R k C) P) (b : E (R k C) Q)
    (l : (R k C).n < P.n) (r : (R k C).n < Q.n) :
    ¬ Match ![B k,P,Q] p := by
  rw [h.padded]
  exact h.shape.separate h.big h.c h.d a b l r

theorem Raw.reflect (h : Raw k C D x p) (h' : Raw k C D y q)
    (hk : 6 ≤ k) (c : mid k C) (d : mid k D)
    (e : Match (pad p i) (pad q j)) : Match x y := by
  have b : top k (p 0) := (h.arms hk c d i).1.symm ▸ Btop hk
  obtain ⟨_,t,v⟩ := h'.arms hk c d j
  have u := ((MarkedCut.order b t v).mp e).2
  cases h with
  | @one W T V g w _ _ _ =>
    cases h' with
    | @one W' T' V' g' w' _ _ m =>
      rcases u with ⟨a,b⟩ | ⟨_,b⟩
      · have a' : E (H k C W T) (H k C W' T') := a
        obtain ⟨a,c⟩ := Hback hk w w' m a'
        exact g.wrap g' a (.inl ⟨c,stemCancel b⟩)
      exact (Hmiss hk w' m (ProfileTrees.law.trans (inSlot _ V i) b)).elim
    | two =>
      rcases u with ⟨a,_⟩|⟨_,a⟩
      · exact (noSmall (Hbig k C W T) a).elim
      exact (noSmall (slotBig (R k C) V i) a).elim
  | @two W T V g w _ _ _ _ =>
    cases h' with
    | one _ w' _ _ m =>
      rcases u with ⟨a,_⟩|⟨_,a⟩
      · exact (Hmiss hk w' m a).elim
      exact (Hmiss hk w' m (ProfileTrees.law.trans (inSlot _ (K k D W T V) i) a)).elim
    | @two W' T' V' g' w' _ _ m n =>
      have a : E (stem (fork (R k C) (K k D W T V)) i)
          (stem (fork (R k C) (K k D W' T' V')) j) := by
        rcases u with ⟨_,a⟩|⟨_,a⟩
        · exact a
        exact (noSmall (slotBig (R k C) (K k D W T V) i) a).elim
      obtain ⟨a,s⟩ := Kback hk w w' m n (stemCancel a)
      exact g.wrap g' a s

theorem reflect (h : Image k C D x i p) (h' : Image k C D y j q)
    (e : Match p q) : Match x y := by
  rw [h.padded,h'.padded] at e
  exact h.shape.reflect h'.shape h.big h.c h.d e

theorem Image.reflect (h : Image k C D x i p) (h' : Image k C D y j q)
    (e : Match p q) : Match x y :=
  MiddlePacket.reflect h h' e


#print axioms Raw.separate
#print axioms Image.separate
#print axioms Raw.reflect
#print axioms reflect
#print axioms Image.reflect
end TreeThree.MiddlePacket
end
