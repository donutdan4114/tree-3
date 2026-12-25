import TreeThree.SectorDomain
import TreeThree.SectorVars
import TreeThree.SectorCharge

/-! The high pairs after the sixth omission. Only two pairs in this
class fit at its initial allowance. -/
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

def Upper (n : Nat) (A T : Tree 1) (x : Trio) :=
  Six n A T x ∧ Within n (Larger n A T) x

theorem upperPair (hn : 5 ≤ n) (u : Big (n+1) U) (v : Big (n+1) V)
    (f : Free n U) (no : ¬ E (spike n) V) (ok : E (m0 n) V → ¬ E A U)
    (l : Larger n A T U) (r : Larger n A T V) : Upper n A T (row (n+1) U V) := by
  have g : Both (row (n+1) U V) (row (n+1) U V) := ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩
  have a := (openSlot hn).mpr ⟨V,U,Inside.swap g,v,u,f⟩
  have b (C : Tree 1) : Ban n (spike n) C (row (n+1) U V) := by
    intro e
    exact (PairStart.compare (by omega) u v e).elim (fun t => f.1 t.1) (fun t => no t.1)
  refine ⟨⟨⟨⟨a,b A⟩,?_⟩,b T⟩,_,_,g,u,v,l,r⟩
  intro e
  exact (PairStart.compare (by omega) u v e).elim (fun t => f.2 t.1) (fun t => ok t.1 t.2)

private theorem upperSide (hn : 5 ≤ n) (m : Upper n A T x) (g : Both x (row (n+1) U V))
    (u : Big (n+1) U) (v : Big (n+1) V) (l : Larger n A T U) (r : Larger n A T V) :
    ¬ E (spike n) U ∧ (E (m0 n) U → E T V) := by
  have b := sectorSix (A:=A) (T:=T) hn
  refine ⟨fun i => b.other m.1 g u v i r,?_⟩
  intro hit
  rcases r with (z|z|z)|z
  · exact (b.other m.1 (Inside.swap g) v u z l).elim
  · exact (m.1.1.1.1.2 (TrioNext.law.trans
      (MixOrder.vec (ProfileTrees.law.refl _) hit z) g.2)).elim
  · exact (m.1.1.2 (TrioNext.law.trans
      (MixOrder.vec (ProfileTrees.law.refl _) hit z) g.2)).elim
  exact z

/-- After the rival pair, both arms necessarily miss the spike and the
ternary marker, and must take one of A or T. -/
theorem upperAfterMT (hn : 5 ≤ n) (m : Upper n A T x) (no : Ban n (m0 n) T x) :
    ∃ U V, Both x (row (n+1) U V) ∧ Big (n+1) U ∧ Big (n+1) V ∧
      Free n U ∧ Free n V ∧ (E A U ∨ E T U) ∧ (E A V ∨ E T V) := by
  obtain ⟨U,V,g,u,v,l,r⟩ := m.2
  obtain ⟨a,b⟩ := upperSide hn m g u v l r
  obtain ⟨c,d⟩ := upperSide hn m (Inside.swap g) v u r l
  have e : ¬ E (m0 n) U := fun i => no (TrioNext.law.trans
    (MixOrder.vec (ProfileTrees.law.refl _) i (b i)) g.2)
  have f : ¬ E (m0 n) V := fun i => no (TrioNext.law.trans
    (MixOrder.vec (ProfileTrees.law.refl _) i (d i)) (Inside.swap g).2)
  refine ⟨_,_,g,u,v,⟨a,e⟩,⟨c,f⟩,?_,?_⟩
  · exact l.imp (fun z => (z.resolve_left a).resolve_left e) id
  exact r.imp (fun z => (z.resolve_left c).resolve_left f) id

private theorem upperFirst (hn : 5 ≤ n) (an : A.n = n+8) (tn : T.n = n+10)
    (m : Upper n A T x) (p : cost x ≤ 3*(n+4)+8) (no : Ban n (m0 n) T x) :
    Both x (row (n+1) A A) := by
  obtain ⟨U,V,g,u,v,_,_,l,r⟩ := upperAfterMT hn m no
  have size := g.price
  rw [bSize] at size
  have hit : E A U ∧ E A V := by
    rcases l with z|z <;> rcases r with j|j
    · exact ⟨z,j⟩
    all_goals have := ProfileTrees.mono z; have := ProfileTrees.mono j; omega
  have e := TrioNext.law.trans
    (MixOrder.vec (ProfileTrees.law.refl (StarWarm.B (n+1))) hit.1 hit.2) g.2
  have price : cost (row (n+1) A A) = 3*(n+4)+8 := by rw [row,cost3,bSize,an]; omega
  exact ⟨TagTail.reverseMatch e (le_antisymm (TrioNext.mono e) (by omega)),e⟩

theorem upperCancel (e : Match (row (n+1) T U) (row (n+1) T V)) : E U V := by
  have put (W) : row (n+1) T W =
      TagTail.put ![StarWarm.B (n+1),T,T] 2 W := by
    funext i
    rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl <;> rfl
  rw [put,put] at e
  exact Second.putCancel e

private theorem missDouble (hn : 5 ≤ n) (t : Big (n+1) T)
    (w : Big (n+1) W) (miss : ¬ E A T) :
    ¬ Match (row (n+1) A A) (row (n+1) T W) := by
  intro e
  exact (PairStart.compare (by omega) t w e).elim (fun h => miss h.1) (fun h => miss h.2)

private def SevenRow (n : Nat) (A T : Tree 1) (x : Trio) :=
  x = row (n+1) A A ∨ ∃ W, x = row (n+1) T W ∧ SectorArm n W

private theorem sevenRows (hn : 5 ≤ n)
    (a : Big (n+1) A) (af : Free n A) (an : A.n = n+8)
    (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) (tn : T.n ≤ n+10) :
    ∃ ws, Play (3*(n+4)+8) ws ∧ reserve ≤ ws.length ∧
      ∀ x ∈ ws, Upper n A T x ∧ SevenRow n A T x := by
  obtain ⟨vs,p,len,all⟩ := sectorWide hn
  have tail : Play (3*(n+4)+8+1) (vs.map (row (n+1) T)) := by
    refine StarWarm.mapped (f:=row (n+1) T) (i:=2*n+14) (fun e => upperCancel e) ?_ p
      (by omega)
    intro V
    rw [row,cost3,bSize]
    omega
  refine ⟨row (n+1) A A :: vs.map (row (n+1) T),⟨?_,?_,tail⟩,?_,?_⟩
  · rw [row,cost3,bSize]; omega
  · intro y m
    obtain ⟨V,h,rfl⟩ := List.mem_map.mp m
    exact missDouble hn t (all V h).1 miss
  · rw [List.length_cons,List.length_map]; omega
  intro x i
  rcases List.mem_cons.mp i with rfl|i
  · have l : Larger n A T A := .inl (.inr (.inr (ProfileTrees.law.refl _)))
    exact ⟨upperPair hn a a af af.1 (fun u => (af.2 u).elim) l l,.inl rfl⟩
  obtain ⟨V,h,rfl⟩ := List.mem_map.mp i
  have w := all V h
  exact ⟨upperPair hn t w.1 tf w.2.1 (fun _ => miss) (.inr (ProfileTrees.law.refl _))
    (.inl (.inr (.inl w.2.2.1))),.inr ⟨V,rfl,w⟩⟩

theorem sevenSupply (eq : n+1 = leaves-1)
    (a : Big (n+1) A) (af : Free n A) (an : A.n = n+8)
    (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) (tn : T.n ≤ n+10) :
    Supply (3*(n+4)+8) (Six n A T) (Within n (Larger n A T)) := by
  obtain ⟨ws,p,l,h⟩ := sevenRows (by unfold leaves at eq; omega) a af an t tf miss tn
  exact ⟨ws,p,l,fun u i => (h u i).1⟩

/-- A ternary packet with marker receiving m0 retains the required
exclusions. It can always be paired with T. -/
theorem upperPacket {G : Tree 1} (hn : 5 ≤ n)
    (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T)
    (g : Big (n+1) G) (no : ¬ E (spike n) G) (hit : E (m0 n) G)
    (u : Big (n+1) U) (v : Big (n+1) V)
    (l : ¬ E (spike n) U) (r : ¬ E (spike n) V) :
    Big (n+1) (pack G U V) ∧ Upper n A T (row (n+1) T (pack G U V)) := by
  have b : Big (n+1) (pack G U V) := by
    refine ⟨MiddlePacket.packMid (by omega) g.1 u.1.2 v.1.2,?_⟩
    rw [packSize]
    have := g.2
    omega
  have m : E (m0 n) (pack G U V) :=
    ProfileTrees.law.trans hit (RayShape.child ![G,U,V] 0)
  refine ⟨b,upperPair hn t b tf ?_ (fun _ => miss)
    (.inr (ProfileTrees.law.refl _)) (.inl (.inr (.inl m)))⟩
  intro e
  obtain ⟨i,a⟩ := Inside.down (by omega : 3 < n+2) e
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact no a
  · exact l a
  exact r a

private def SevenImage (n : Nat) (T : Tree 1) (x y : Trio) :=
  ∃ U V, Both x (row (n+1) U V) ∧ Big (n+1) U ∧ Big (n+1) V ∧ Free n U ∧ Free n V ∧
    y = row (n+1) T (pack (m0 n) U V)

private theorem SevenImage.back (h : SevenImage n T x y) {u v : Trio}
    (k : SevenImage n T u v) (e : Match y v) : Match x u := by
  obtain ⟨_,_,g,_,_,_,_,rfl⟩ := h
  obtain ⟨_,_,f,_,_,a,b,rfl⟩ := k
  exact TrioNext.law.trans g.1 (TrioNext.law.trans
    (MixOrder.either (ProfileTrees.law.refl _) (MixPair.reflect a.2 b.2 (upperCancel e))) f.2)

private theorem SevenImage.info (h : SevenImage n T x y) (hn : 5 ≤ n)
    (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) :
    Upper n A T y ∧ ∀ z, SevenRow n A T z → ¬ Match z y := by
  obtain ⟨U,V,g,u,v,l,r,rfl⟩ := h
  obtain ⟨b,i⟩ := upperPacket hn t tf miss (InsideWarm.markers hn).2.1
    (InsideWarm.exclusions hn).1 (ProfileTrees.law.refl _) u v l.1 r.1
  refine ⟨i,?_⟩
  rintro z (rfl|⟨W,rfl,w⟩)
  · exact missDouble hn t b miss
  exact fun e => w.notPack hn l.2 r.2 (upperCancel e)

private theorem replaySeven (hn : 5 ≤ n) (tn : T.n = n+10)
    (p : Play s xs) (m : ∀ x ∈ xs, Upper n A T x)
    (no : ∀ x ∈ xs, Ban n (m0 n) T x) :
    ∃ ys, Play (s+(2*n+17)) ys ∧ ys.length = xs.length ∧
      ∀ y ∈ ys, ∃ x ∈ xs, SevenImage n T x y := by
  induction xs generalizing s with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨U,V,g,u,v,a,b,_⟩ := upperAfterMT hn (m _ (.head _)) (no _ (.head _))
    have h : SevenImage n T x (row (n+1) T (pack (m0 n) U V)) :=
      ⟨_,_,g,u,v,a,b,rfl⟩
    obtain ⟨ys,q,l,k⟩ := ih p.2.2 (fun y j => m y (.tail _ j)) (fun y j => no y (.tail _ j))
    rw [show s+1+(2*n+17) = s+(2*n+17)+1 by omega] at q
    refine ⟨row (n+1) T (pack (m0 n) U V)::ys,⟨?_,?_,q⟩,by simp [l],?_⟩
    · have price := p.1
      rw [g.price,bSize] at price
      rw [row,cost3,bSize,packSize,(markerSizes n).2.1]
      omega
    · intro z j e
      obtain ⟨w,i,f⟩ := k _ j
      exact p.2.1 _ i (h.back f e)
    intro z j
    rcases List.mem_cons.mp j with rfl|j
    · exact ⟨_,.head _,h⟩
    obtain ⟨w,i,f⟩ := k _ j
    exact ⟨_,.tail _ i,f⟩

/-- In the optimal high block the seventh strict pair consists of
two copies of the companion chosen at the fourth pair. -/
theorem seventh (eq : n+1 = leaves-1)
    (a : Big (n+1) A) (af : Free n A) (an : A.n = n+8)
    (t : Big (n+1) T) (tf : Free n T) (miss : ¬ E A T) (tn : T.n = n+10)
    (o : Opt (3*(n+4)+8) (Upper n A T) (x::xs)) :
    Both x (row (n+1) A A) := by
  have hn : 5 ≤ n := by unfold leaves at eq; omega
  apply upperFirst hn an tn (o.2.1 _ (.head _)) o.1.1
  intro hit
  have fee : cost (row (n+1) (m0 n) T) = 3*(n+4)+8 := by
    rw [row,cost3,bSize,(markerSizes n).2.1,tn]
    omega
  have back := TagTail.reverseMatch hit
    (le_antisymm (TrioNext.mono hit) (o.1.1.trans fee.ge))
  obtain ⟨ws,p,len,h⟩ := sevenRows hn a af an t tf miss tn.le
  obtain ⟨ys,q,l,k⟩ := replaySeven hn tn o.1.2.2 (fun z j => o.2.1 _ (.tail _ j))
    (fun z j e => o.1.2.1 _ j (TrioNext.law.trans back e))
  have enough := reserveSize eq
  have good (z) (j : z ∈ ys) : Upper n A T z ∧ ∀ w, SevenRow n A T w → ¬ Match w z := by
    obtain ⟨_,_,f⟩ := k z j
    exact f.info hn t tf miss
  have play : Play (3*(n+4)+8) (ws ++ ys) :=
    DecimalExchange.join p (TreeResearch.relax q (by omega))
      (fun w i z j => (good z j).2 w (h w i).2)
  have bound := o.2.2 _ play (List.forall_mem_append.mpr
    ⟨fun w i => (h w i).1,fun z j => (good z j).1⟩)
  rw [List.length_append,List.length_cons] at bound
  omega

#print axioms upperPair
#print axioms upperAfterMT
#print axioms upperCancel
#print axioms sevenSupply
#print axioms upperPacket
#print axioms seventh
end TreeThree.AfterSpike
end
