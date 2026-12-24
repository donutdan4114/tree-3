import TreeThree.MiddleTrim
import TreeThree.MiddlePacket

/-! Both nonfixed arms of a pair can be above the minimum exactly when
two of the three arms have more than k+3 vertices. -/
noncomputable section
namespace TreeThree.MiddleSingle
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (up upIn upSize)
open StarWarm (B J noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open MixOrder (Both)
open MarkedCut (mid)
open MiddleCut (Pairs bTop)
open TrioNext (Opt Live)
open ArmReplay (stem stemSize stemIn)
open MixPair (pack packSize)

variable {k s r t i n : Nat} {C D T V W T' V' : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}

def Tall (k : Nat) (x : Trio) :=
  ∃ i j, i ≠ j ∧ k+3 < (x i).n ∧ k+3 < (x j).n

def Large (k : Nat) (x : Trio) := Pairs k x ∧ Tall k x
def Single (k : Nat) (x : Trio) := Pairs k x ∧ ¬ Tall k x

def line (k : Nat) (T : Tree 1) : Trio := ![B k,J k,T]

theorem Tall.map (a : Tall k x) (e : Match x y) : Tall k y := by
  obtain ⟨i,j,l,u,v⟩ := a
  obtain ⟨f,h,p⟩ := e
  exact ⟨f i,f j,h.ne l,u.trans_le (ProfileTrees.mono (p i)),v.trans_le (ProfileTrees.mono (p j))⟩

theorem tall (g : Both x ![B k,T,V]) :
    Tall k x ↔ k+3 < T.n ∧ k+3 < V.n := by
  refine ⟨fun a => ?_,fun h => Tall.map (x:=![B k,T,V]) ⟨1,2,by decide,h.1,h.2⟩ g.2⟩
  obtain ⟨i,j,d,l,r⟩ := a.map g.1
  have nz (a : Fin 3) (h : k+3 < (![B k,T,V] a).n) : a ≠ 0 := by
    rintro rfl
    exact (not_lt_of_ge (bSize k).le) h
  have two : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) :=
    (by decide : ∀ i j : Fin 3, i ≠ j → i ≠ 0 → j ≠ 0 →
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) i j d (nz i l) (nz j r)
  rcases two with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨l,r⟩
  exact ⟨r,l⟩

theorem lineCost (k T) : cost (line k T) = 2*(k+3)+T.n := by
  rw [line,cost3,bSize,jSize]
  omega

theorem lineOK (hk : 6 ≤ k) (a : mid k T) : Single k (line k T) := by
  have g : Both (line k T) ![B k,J k,T] := ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩
  exact ⟨MiddleCut.literal hk g (JointWarm.mid hk) a,
    fun h => (not_lt_of_ge (jSize k).le) ((tall g).mp h).1⟩

theorem lineMap (e : E T V) : Match (line k T) (line k V) :=
  MixOrder.vec (ProfileTrees.law.refl _) (ProfileTrees.law.refl _) e

theorem lineBack (hk : 6 ≤ k) (v : mid k V) (e : Match (line k T) (line k V)) : E T V := by
  rcases ((MarkedCut.order (bTop hk) (JointWarm.mid hk) v).mp e).2 with ⟨_,g⟩|⟨h,g⟩
  · exact g
  exact ProfileTrees.law.trans g h

theorem Single.view (a : Single k x) : ∃ T, Both x (line k T) ∧ mid k T := by
  obtain ⟨T,V,g,t,v,h⟩ := a.1.orient
  have l : T.n ≤ k+3 := le_of_not_gt (fun u => a.2 ((tall g).mpr ⟨u,u.trans_le h⟩))
  have b := TrioNext.reverse t.1 (le_antisymm (ProfileTrees.mono t.1) (l.trans (jSize _).ge))
  exact ⟨V,⟨TrioNext.law.trans g.1 (MixOrder.vec (ProfileTrees.law.refl _) b (ProfileTrees.law.refl _)),
    TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) t.1 (ProfileTrees.law.refl _)) g.2⟩,v⟩

theorem expand (hk : 6 ≤ k) (x) (a : Pairs k x) (n : ¬ Tall k x) :
    ∃ y, Pairs k y ∧ ¬ Tall k y ∧ cost y = cost x+1 ∧ Match x y := by
  obtain ⟨T,g,t⟩ := Single.view ⟨a,n⟩
  have p := lineOK hk (JointWarm.Middle.raise hk t)
  refine ⟨_,p.1,p.2,?_,TrioNext.law.trans g.1 (lineMap (upIn _))⟩
  have h := le_antisymm (TrioNext.mono g.1) (TrioNext.mono g.2)
  rw [h,lineCost,lineCost,upSize]
  omega

theorem shrinkArm (t : mid k T) (l : k+3 < T.n) :
    ∃ V, mid k V ∧ V.n = k+4 ∧ E V T := by
  obtain ⟨a⟩ := t.1
  obtain ⟨V,h,g,f,_⟩ := MarkedPruning.interpolate a (by rw [jSize]; omega : (J k).n ≤ k+4) l
  exact ⟨V,⟨⟨g⟩,fun m => t.2 (ProfileTrees.law.trans m ⟨f⟩)⟩,h,⟨f⟩⟩

theorem shrink (hk : 6 ≤ k) (a : Large k x) :
    ∃ y, Large k y ∧ cost y = 3*(k+3)+2 ∧ Match y x := by
  obtain ⟨T,V,g,t,v,_⟩ := a.1.orient
  obtain ⟨l,r⟩ := (tall g).mp a.2
  obtain ⟨T',t',u,e⟩ := shrinkArm t l
  obtain ⟨V',v',w,f⟩ := shrinkArm v r
  have b : Both ![B k,T',V'] ![B k,T',V'] := ⟨TrioNext.law.refl _,TrioNext.law.refl _⟩
  refine ⟨_,⟨MiddleCut.literal hk b t' v',(tall b).mpr (by omega)⟩,?_,
    TrioNext.law.trans (MixOrder.vec (ProfileTrees.law.refl _) e f) g.2⟩
  rw [cost3,bSize,u,w]
  omega

theorem reserve (hk : 6 ≤ k) (big : 3*(k+3)+2 ≤ s) (a : Large k x) (more : s < cost x) :
    ∃ ws, Play s ws ∧ ws.length+(3*(k+3)+1) = s ∧ ∀ w ∈ ws, Large k w ∧ Match w x := by
  obtain ⟨y,b,l,e⟩ := shrink hk a
  obtain ⟨p,ys,play,_,len,h⟩ := MarkedTrim.chain (MiddleCut.productThree hk a.1.1)
    (MiddleCut.productThree hk b.1.1) e (by omega : cost y ≤ s) more.le
  refine ⟨p::ys,play,by omega,?_⟩
  intro w m
  obtain ⟨_,g,f,_⟩ := h w m
  have pairs : Pairs k w :=
    ⟨MiddleCut.between hk b.1.1 a.1.1 g f,fun d => a.1.2 (d.map f)⟩
  exact ⟨⟨pairs,b.2.map g⟩,f⟩

#print axioms Tall.map
#print axioms tall
#print axioms lineCost
#print axioms lineOK
#print axioms lineMap
#print axioms lineBack
#print axioms Single.view
#print axioms expand
#print axioms shrinkArm
#print axioms shrink
#print axioms reserve
end TreeThree.MiddleSingle
end
