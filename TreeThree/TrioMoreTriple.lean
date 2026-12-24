import TreeThree.TrioMorePair

/-! Within the three nontrivial components, first exhaust triples
of size at least three in each position, then fix one edge. -/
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

def raise (a : Fin 3 → Bi) := arms edge (fun i : Fin 2 => a i.succ)
def row (A D : Bi) := raise (low A D)

theorem risePlain (p : Plain a) : Plain (raise a) := by
  intro i
  cases i using Fin.cases with
  | zero => exact Eight.stem
  | succ j => exact p j.succ

theorem riseSize (s : Payload w) (h : a 0 = leaf C) :
    (root w (raise a)).nodes.length = (root w a).nodes.length + 1 := by
  rw [rootSize s, rootSize s, total, total, h]
  change 5 + (2 + (a 1).nodes.length + (a 2).nodes.length) =
     5 + (1 + (a 1).nodes.length + (a 2).nodes.length) + 1
  omega

theorem riseFits (u : a 0 = leaf C) (v : b 0 = leaf C) :
    Fits (raise a) (raise b) ↔ Fits a b := by
  have ra : arms (leaf C) (fun i : Fin 2 => a i.succ) = a := by
    funext i
    cases i using Fin.cases with
    | zero => exact u.symm
    | succ _ => rfl
  have rb : arms (leaf C) (fun i : Fin 2 => b i.succ) = b := by
    funext i
    cases i using Fin.cases with
    | zero => exact v.symm
    | succ _ => rfl
  constructor
  · intro f
    simpa only [ra, rb] using MixedOrder.add (MixedOrder.cancel f) (leaf C)
  intro f
  rw [← ra,← rb] at f
  exact MixedOrder.add (MixedOrder.cancel f) edge

theorem rowFits : Fits (row A D) (row X Y) ↔ Fits (low A D) (low X Y) :=
  riseFits (a:=low A D) (b:=low X Y) rfl rfl

def EdgePair (w : Bi) (T : Small.Bi) :=
  ∃ A D, ¬Has A ∧ ¬Has D ∧ 2 ≤ A.nodes.length ∧ A.nodes.length ≤ D.nodes.length ∧
    SameTree (root w (row A D)) T

def LargeTriple (w : Bi) := Outside (AllThree w) (Down (EdgePair w))

theorem edgeOf (c : ¬ Has A) (d : ¬ Has D) (a : 2 ≤ A.nodes.length) (b : 2 ≤ D.nodes.length)
    (e : SameTree (root w (row A D)) T) : EdgePair w T := by
  rcases Nat.le_total A.nodes.length D.nodes.length with l|l
  · exact ⟨A,D,c,d,a,l,e⟩
  refine ⟨D,A,d,c,b,l,?_,?_⟩
  · exact ProfileTrees.law.trans (cmp w (rowFits.mpr (flipLow D A))) e.1
  exact ProfileTrees.law.trans e.2 (cmp w (rowFits.mpr (flipLow A D)))

theorem edgePermit (s : Payload w) (T : Small.Bi) (h : EdgePair w T) : AllThree w T := by
  obtain ⟨A,D,c,d,a,l,e⟩ := h
  apply (thickCriterion s (risePlain (lowPlain c d)) e).mpr
  intro i
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact le_rfl
  · exact a
  exact a.trans l

theorem edgeExtend (s : Payload w) : Phase.Extends (EdgePair w) := by
  rintro T ⟨A,D,c,d,a,l,e⟩
  have big : A.nodes.length ≤ (unary C D).nodes.length := by rw [T5.unarySize]; omega
  refine ⟨_,⟨A,unary C D,c,upGreen d,a,big,idTree _⟩,?_,ProfileTrees.law.trans e.2
    (cmp w (rowFits.mpr (selfLow (EChain.self A) (SevenArms.up D))))⟩
  change (root w (row A (unary C D))).nodes.length = _
  rw [←e.size,row,row,riseSize s (by rfl),riseSize s (a:=low A D) (by rfl),
    lowSize s,lowSize s,T5.unarySize D]
  omega

theorem tripleStop (s : Payload w) (e : SameTree (root w a) T)
    (l : ∀ i, 3 ≤ (a i).nodes.length) : ¬ Down (EdgePair w) T := by
  rintro ⟨V,⟨A,D,c,d,_,_,f⟩,h⟩
  obtain ⟨g,inj,sub⟩ := matchRoot s (risePlain (lowPlain c d)) (ProfileTrees.law.trans e.1
    (ProfileTrees.law.trans h f.2))
  obtain ⟨i,q⟩ := Finite.surjective_of_injective inj 0
  have m := sub i
  rw [q] at m
  have : (a i).nodes.length ≤ 2 := EChain.mono m
  exact absurd ((l i).trans this) (by decide)

theorem edgeOrLarge (s : Payload w) (h : AllThree w T) :
    EdgePair w T ∨ ∃ a, Plain a ∧ (∀ i, 3 ≤ (a i).nodes.length) ∧ SameTree (root w a) T := by
  obtain ⟨a,p,f,e⟩ := QuadPhase.beginAt h.1
  have l := (thickCriterion s p e).mp h
  by_cases q : 3 ≤ (a 0).nodes.length
  · exact .inr ⟨a,p,fun i => q.trans (f i),e⟩
  have edge0 := NineCover.greenEdge (p 0) (l 0)
  have n : (a 0).nodes.length = 2 := by have := l 0; omega
  let b := row (a 1) (a 2)
  have m : Fits b a := by
    refine ⟨id,Function.injective_id,?_⟩
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact edge0
    · exact EChain.self _
    exact EChain.self _
  have sz : (root w b).nodes.length = (root w a).nodes.length := by
    rw [rootSize s,rootSize s,total,total,n]
    rfl
  exact .inl (edgeOf (p 1) (p 2) (l 1) (l 2) ⟨ProfileTrees.law.trans (cmp w m) e.1,
    ProfileTrees.law.trans e.2 ((NativeBranches.exact ..).mp (SevenArms.rev (frameEnter m _) sz))⟩)

theorem tripleClosed (s : Payload w) (T : Small.Bi) (h : AllThree w T)
    (q : Down (EdgePair w) T) : EdgePair w T := by
  rcases edgeOrLarge s h with a|⟨a,_,l,e⟩
  · exact a
  exact (tripleStop s e l q).elim

theorem tripleBase (s : Payload w) : SmallBase 14 (AllThree w) (EdgePair w) := by
  intro T h no
  rcases edgeOrLarge s h with a|⟨a,p,l,e⟩
  · exact (no (down a)).elim
  choose b c n d using (fun i => pruneThree (p i) (l i))
  have hit := cmp w (a:=b) (b:=a) ⟨id,Function.injective_id,d⟩
  have big (i) := (n i).ge
  have base := (thickCriterion s c (idTree (root w b))).mpr
    (fun i => Nat.le_trans (by decide : 2 ≤ 3) (big i))
  refine ⟨_,?_,ProfileTrees.law.trans hit e.1,tripleStop s (idTree _) big,?_⟩
  · change (root w b).nodes.length = _
    rw [rootSize s,total,n,n,n]
  intro U u v
  exact ⟨TrioPrune.retain s base.1 h.1 u v,ProfileTrees.law.trans base.2 u⟩

theorem firstAvoid (s : Payload w) (g : AllThree w U)
    (e : E (real (root w (low A D))) U) : E (real (root w (row A D))) U := by
  obtain ⟨a,p,eq⟩ := g.1
  have l := (thickCriterion s p eq).mp g
  obtain ⟨f,inj,sub⟩ := matchRoot s p (ProfileTrees.law.trans e eq.2)
  refine ProfileTrees.law.trans (cmp w ⟨f,inj,?_⟩) eq.1
  intro i
  cases i using Fin.cases with
  | zero => exact NineCover.greenEdge (p _) (l _)
  | succ k => exact sub k.succ

theorem outLeaf (u : Row A D) : u.out 0 = leaf C := by cases u <;> rfl

theorem coded (w : Bi) (c : ¬ Has A) (d : ¬ Has D) (u : Row A D) :
    EdgePair w (real (root w (raise u.out))) := by
  cases u with
  | left v p =>
    exact edgeOf (highGreen d) (Eleven.Pack.noBlue c p) (by rw [highSize]; omega)
      (by rw [Eleven.Pack.frameSize]; have := NineCover.pos A; omega) (idTree _)
  | right v p =>
    exact edgeOf (highGreen c) (Eleven.Pack.noBlue d p) (by rw [highSize]; omega)
      (by rw [Eleven.Pack.frameSize]; have := NineCover.pos D; omega) (idTree _)
  | both X v h p =>
    exact edgeOf (rc h) (Eleven.Pack.noBlue c p) (by rw [rsize]; omega)
      (by rw [Eleven.Pack.frameSize]; have := NineCover.pos A; omega) (idTree _)

theorem replayEdges (s : Payload w) (big : 31 ≤ j) (g : EdgePair w T)
    (ok : TreeLegal j (T::xs)) (all : ∀ U ∈ xs, AllThree w U) : Replay j (EdgePair w) xs := by
  obtain ⟨A,D,c,d,a,l,e⟩ := g
  have fit : 7 + A.nodes.length + D.nodes.length ≤ j := by
    have q := e.size.le.trans ok.1
    rw [row,riseSize s (by rfl),lowSize s] at q
    omega
  refine charge (k:=13+2*A.nodes.length) s big (fun x : Row A D => root w x.old)
    (fun x => root w (raise x.out)) (fun i => root w (raise (front A i)))
    ?_ ?_ ?_ (by omega) ?_ (coded w c d) ?_ ok.2.2 ?_
  · intro i
    have q := Row.price s (j:=j-1) (by omega : 6+A.nodes.length+D.nodes.length ≤ j-1) i
    rw [riseSize s (outLeaf i)]
    change _ ≤ (root w i.old).nodes.length + (j-1)
    omega
  · intro x y u
    have q := matchRoot s (risePlain (y.plain c d)) ((NativeBranches.exact ..).mp u)
    exact frameEnter (Row.reflect l ((riseFits (outLeaf x) (outLeaf y)).mp q)) _
  · intro i
    rw [riseSize s (by rfl),frontSize s c]
    omega
  · intro i x f
    exact frontMiss c i x ((riseFits (a:=front A i) rfl (outLeaf x)).mp
      (matchRoot s (risePlain (x.plain c d)) f))
  · intro i
    exact edgeOf (stems (rc c) i).1 (rc c)
      (by rw [(stems (rc c) i).2.2,rsize]; omega) (by rw [rsize]; omega) (idTree _)
  intro U m
  exact chooseRow (all U m).1 (fun f =>
    ok.2.1 U m (ProfileTrees.law.trans e.2 (firstAvoid s (all U m) f)))

theorem cutThick (s : Payload w) (big : 31 ≤ t) (opt : Best t (AllThree w) xs) :
    ∃ pre tail, xs = pre ++ tail ∧ Best t (LargeTriple w) pre ∧
      Best (t+pre.length) (EdgePair w) tail :=
  split big (edgePermit s) (tripleBase s) (by decide) (tripleClosed s) (replayEdges s) (edgeExtend s) opt

#print axioms cutThick
end TreeThree.TrioMore
