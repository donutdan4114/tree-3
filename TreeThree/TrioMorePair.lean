import TreeThree.TrioMoreCut

/-! In the group with exactly one singleton, the first two-vertex
component separates two independent optima. -/
namespace TreeThree.TrioMore
open TreeResearch GlobalExchange NativeBranches FundingShapes EJ
open T5 (frame arms high)
open EightCover (two)
open MixedOrder (Fits frameEnter)
open Eleven (Triple)
open QuadPhase (Plain root rootSize total matchRoot upGreen highGreen highSize)
open Shift (Payload)
open Small (E)
open MarkedNext (SameTree)
open Phase (Best)
open Trio

variable {w A D X Y Z : Bi} {T U V : Small.Bi} {a b : Fin 3 → Bi}
  {t k j n : Nat} {xs : List Small.Bi}

def LastEdge (w : Bi) (T : Small.Bi) := ∃ X, ¬Has X ∧ 2 ≤ X.nodes.length ∧
    SameTree (root w (low edge X)) T

def LargePair (w : Bi) := Outside (Both w) (Down (LastEdge w))

theorem pairForm (s : Payload w) (h : Both w T) :
    ∃ A D, ¬ Has A ∧ ¬ Has D ∧ 2 ≤ A.nodes.length ∧ A.nodes.length ≤ D.nodes.length ∧
      SameTree (root w (low A D)) T := by
  obtain ⟨⟨A,D,c,d,l,e⟩,q⟩ := h
  exact ⟨A,D,c,d,((TrioPrune.heavyHalf s c d).mp (ProfileTrees.law.trans q e.2)).1,l,e⟩

theorem bothOf (s : Payload w) (c : ¬ Has A) (d : ¬ Has D)
    (a : 2 ≤ A.nodes.length) (b : 2 ≤ D.nodes.length) (e : SameTree (root w (low A D)) T) :
    Both w T :=
  ⟨pairOf c d e, ProfileTrees.law.trans ((TrioPrune.heavyHalf s c d).mpr ⟨a,b⟩) e.1⟩

theorem lastOf (c : ¬ Has X) (h : 2 ≤ X.nodes.length) (w : Bi) :
    LastEdge w (real (root w (low edge X))) := ⟨X,c,h,idTree _⟩

theorem lastPermit (s : Payload w) (T : Small.Bi) (g : LastEdge w T) : Both w T := by
  obtain ⟨X,c,h,e⟩ := g
  exact bothOf s Eight.stem c (by decide) h e

theorem lastExtend (s : Payload w) : Phase.Extends (LastEdge w) := by
  rintro T ⟨X,c,h,e⟩
  have big : 2 ≤ (unary C X).nodes.length := by rw [T5.unarySize]; omega
  refine ⟨_,lastOf (upGreen c) big w,?_,ProfileTrees.law.trans e.2
    (cmp w (selfLow (EChain.self edge) (SevenArms.up X)))⟩
  change (root w (low edge (unary C X))).nodes.length = _
  rw [←e.size,lowSize s,lowSize s,show (unary C X).nodes.length = X.nodes.length + 1 by rw [T5.unarySize]]
  omega

theorem pairStop (s : Payload w) (e : SameTree (root w (low A D)) T)
    (a : 3 ≤ A.nodes.length) (b : 3 ≤ D.nodes.length) : ¬ Down (LastEdge w) T := by
  rintro ⟨V,⟨X,c,_,f⟩,h⟩
  have q := matchRoot s (lowPlain Eight.stem c) (ProfileTrees.law.trans e.1
    (ProfileTrees.law.trans h f.2))
  rcases splitLow q with ⟨x,_⟩|⟨_,x⟩
  · have : A.nodes.length ≤ 2 := EChain.mono x
    omega
  have : D.nodes.length ≤ 2 := EChain.mono x
  omega

theorem pairClosed (s : Payload w) (T : Small.Bi) (h : Both w T)
    (q : Down (LastEdge w) T) : LastEdge w T := by
  obtain ⟨A,D,c,d,a,l,e⟩ := pairForm s h
  have size : A.nodes.length = 2 := by
    by_contra ne
    exact pairStop s e (by omega) (by omega) q
  have f := NineCover.greenEdge c a
  exact ⟨D,d,a.trans l,ProfileTrees.law.trans (cmp w (selfLow f (EChain.self D))) e.1,
    ProfileTrees.law.trans e.2 (cmp w (selfLow (SevenArms.rev f size.symm) (EChain.self D)))⟩

theorem largeArms (s : Payload w) (h : LargePair w T) :
    ∃ A D, ¬ Has A ∧ ¬ Has D ∧ 3 ≤ A.nodes.length ∧ 3 ≤ D.nodes.length ∧
      SameTree (root w (low A D)) T := by
  obtain ⟨A,D,c,d,a,l,e⟩ := pairForm s h.1
  have large : 3 ≤ A.nodes.length := by
    by_contra small
    have size : A.nodes.length = 2 := by omega
    have f := NineCover.greenEdge c a
    exact h.2 (down ⟨D,d,a.trans l,ProfileTrees.law.trans (cmp w (selfLow f (EChain.self D))) e.1,
      ProfileTrees.law.trans e.2 (cmp w (selfLow (SevenArms.rev f size.symm) (EChain.self D)))⟩)
  exact ⟨A,D,c,d,large,large.trans l,e⟩

theorem pairBase (s : Payload w) : SmallBase 12 (Both w) (LastEdge w) := by
  intro T h no
  obtain ⟨A,D,c,d,a,l,e⟩ := largeArms s ⟨h,no⟩
  obtain ⟨X,x,u,eX⟩ := pruneThree c a
  obtain ⟨Y,y,v,eY⟩ := pruneThree d l
  have base := bothOf s x y (by omega) (by omega) (idTree (root w (low X Y)))
  refine ⟨_,?_,ProfileTrees.law.trans (cmp w (selfLow eX eY)) e.1,
    pairStop s (idTree _) (by omega) (by omega),?_⟩
  · change (root w (low X Y)).nodes.length = _
    rw [lowSize s,u,v]
  intro U p q
  rw [Both,←pairIff s] at base h ⊢
  exact ⟨⟨TrioPrune.retain s base.1.1 h.1.1 p q,avoidIdeal _ _ _ q h.1.2⟩,
    ProfileTrees.law.trans base.2 p⟩

theorem replay (s : Payload w) (big : 31 ≤ j) (g : LastEdge w T)
    (ok : TreeLegal j (T::xs)) (all : ∀ U ∈ xs, Both w U) : Replay j (LastEdge w) xs := by
  obtain ⟨X,c,h,e⟩ := g
  have fit : 8 + X.nodes.length ≤ j := by
    have q := e.size.le.trans ok.1
    rw [lowSize s] at q
    exact q
  let S := { a : Fin 3 → Bi // Plain a ∧ ∀ i, ¬Enters X (a i) }
  let old (u : S) := root w u.val
  let out (u : S) := root w (low edge (frame X u.val))
  let pad (k : Nat) := root w (low edge (stem C k (high X)))
  have pure (u : S) : ¬Has (frame X u.val) := Eleven.Pack.noBlue c u.property.1
  refine charge (k:=10+X.nodes.length) s big old out pad ?_ ?_ ?_ (by omega) ?_ ?_ ?_ ok.2.2 ?_
  · intro u
    unfold out old
    rw [lowSize s,rootSize s,Eleven.Pack.frameSize]
    simp only [show List.finRange 3 = [0,1,2] by decide,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,total,show edge.nodes.length = 2 by rfl]
    omega
  · intro u v f
    have cmp := matchRoot s (lowPlain Eight.stem (pure v)) ((NativeBranches.exact ..).mp f)
    exact frameEnter (Eleven.Pack.frameOrder v.property.2 (strip cmp)) _
  · intro k
    unfold pad
    rw [lowSize s,(stems (highGreen c) k).2.2,highSize,show edge.nodes.length = 2 by rfl]
    omega
  · intro k u f
    have cmp := matchRoot s (lowPlain Eight.stem (pure u)) f
    exact noPack u.property.2 (into (stems (highGreen c) k).2.1 (strip cmp))
  · intro i
    exact lastOf (pure i) (by rw [Eleven.Pack.frameSize]; omega) w
  · intro k
    exact lastOf (stems (highGreen c) k).1 (by rw [(stems (highGreen c) k).2.2,highSize]; omega) w
  intro U m
  obtain ⟨A,D,ca,cd,a,l,r⟩ := pairForm s (all U m)
  refine ⟨⟨low A D,lowPlain ca cd,?_⟩,r⟩
  intro i f
  have ban (p : Fits (low edge X) (low A D)) := ok.2.1 U m (ProfileTrees.law.trans e.2
    (ProfileTrees.law.trans (cmp w p) r.1))
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
  · have : X.nodes.length ≤ 1 := EChain.mono f
    omega
  · have b : Fits (low edge X) (low D A) := selfLow (NineCover.greenEdge cd (a.trans l)) f
    obtain ⟨u,i,p⟩ := b
    obtain ⟨v,k,r⟩ := flipLow D A
    exact ban ⟨v ∘ u,k.comp i,fun z => into (p z) (r (u z))⟩
  exact ban (selfLow (NineCover.greenEdge ca a) f)

theorem cutMiddle (s : Payload w) (big : 31 ≤ t) (opt : Best t (Both w) xs) :
    ∃ pre tail, xs = pre ++ tail ∧ Best t (LargePair w) pre ∧
      Best (t+pre.length) (LastEdge w) tail :=
  split big (lastPermit s) (pairBase s) (by decide) (pairClosed s) (replay s) (lastExtend s) opt

#print axioms cutMiddle
end TreeThree.TrioMore
