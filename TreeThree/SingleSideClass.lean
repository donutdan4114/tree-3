import TreeThree.SingleSideRay

/-! The two small sides of each type exist and fit the price range. -/
noncomputable section
namespace TreeThree.SingleSide
open TreeResearch GlobalExchange
open ProfileTrees (E)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (top mid)
open LeastUpper (Fixed Game Above)
open MiddleSingle (Large Single line)
open MiddlePacket (R)
variable {k s r t n i j : Nat} {L C D W T V U T' V' : Tree 1} {x y z p q : Trio}
  {pre xs ys ws : List Trio}
variable {P : Tree 1 → Prop}
open GuardPair (fork forkSize)
open RayShape (node up upSize tip bush upIn tipIn bushSize tipSize project)
open LeastUpper (Cover Domain)
open MiddleCut (Strict start)
open StarWarm (more)
open UpperSteps (After Shallow branch edge double sizes term)
open FiveRows (side sideSize)
open SideSteps (One Many)
open RayShape (ray chain)
variable {b : Bool}

private theorem low {n : Nat} {f : Fin n → Tree 1} (hk : 6 ≤ k) (a : n ≤ 4)
    {i : Fin n} (h : f i = B k) (small : ∀ j, f j = B k ∨ (f j).n ≤ 4) :
    Shallow k (node f) := by
  have sub : E (up (B k)) (node f) := RayShape.align (fun _ => i)
    (fun {_ _} _ => Subsingleton.elim _ _) (fun _ => h.symm ▸ ProfileTrees.law.refl _)
  have miss {W : Tree 1} (z : 4 < W.n) (m : ¬ E W (B k)) (j : Fin n) :
      ¬ E W (f j) := by
    rcases small j with e|l
    · rw [e]
      exact m
    exact noSmall (by omega)
  have no {d : Nat} {g : Fin d → Tree 1} (b : 4 < d) (z : 4 < (node g).n)
      (m : ¬ E (node g) (B k)) : ¬ E (node g) (node f) := by
    intro e
    rcases project e with ⟨p,inj,_⟩|⟨j,u⟩
    · have := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
      omega
    exact miss z m j u
  refine ⟨⟨⟨ProfileTrees.law.trans (upIn _) sub,
    no (by omega : 4 < k+1) (by change 4 < (J k).n; rw [jSize]; omega) (MiddleCut.bTop hk).2⟩,
    no (by omega : 4 < k+3) (by change 4 < (bush (k+3)).n; rw [bushSize]; omega)
    (noSmall (by change (bush (k+3)).n > (B k).n; rw [bushSize,bSize]; omega)),sub⟩,?_⟩
  intro e
  obtain ⟨j,g⟩ := UpperSteps.childOver e
  exact miss (by rw [upSize,bSize]; omega : 4 < (up (B k)).n)
    (noSmall (by rw [upSize]; omega)) j g

theorem deep (hk : 6 ≤ k) (b : Bool) (l : 3 ≤ i) (u : i ≤ 4) :
    Deep k (label k b i) := by
  have sz := price k b i (by omega)
  have h := sizes k
  have w : Shallow k (label k b i) := by
    apply low hk (by decide : 2 ≤ 4) (i:=0) rfl
    intro j
    rcases (by decide : ∀ a : Fin 2, a=0 ∨ a=1) j with rfl|rfl
    · exact .inl rfl
    exact .inr ((RayShape.size b (by omega : 1 ≤ i)).le.trans u)
  refine ⟨⟨SideSteps.bigOf hk w (by omega),?_⟩,by omega⟩
  intro e
  rcases project e with ⟨p,inj,_⟩|⟨j,a⟩
  · have := NativeChildren.finiteInjection p (fun _ _ => @inj _ _)
    omega
  have v := ProfileTrees.mono a
  change (side k).n ≤ (![B k,ray b i] j).n at v
  rcases (by decide : ∀ a : Fin 2, a=0 ∨ a=1) j with rfl|rfl
  · change (side k).n ≤ (B k).n at v
    rw [bSize] at v; omega
  change (side k).n ≤ (ray b i).n at v
  rw [RayShape.size b (by omega)] at v; omega

theorem covered (hk : 6 ≤ k) (b : Bool) :
    Cover (edge k) (One k) (label k b 3) :=
  ⟨(deep hk b le_rfl (by decide)).1,by rw [price _ _ _ (by decide)]; have := sizes k; omega⟩

theorem classOf (hk : 6 ≤ k) (b : Bool) : OneCover.Class k (label k b 3) (Tail k b) where
  base := ⟨deep hk b le_rfl (by decide),distinct _ _ _⟩
  some := ⟨label k b 4,⟨deep hk b (by decide) le_rfl,distinct _ _ _⟩,
    by rw [price _ _ _ (by decide),price _ _ _ (by decide)]⟩
  good := by
    intro W w
    obtain ⟨i,l,_,_,r⟩ := form hk w
    exact ⟨((domain hk).good w.1.1).1,ProfileTrees.law.trans
      (mono (RayShape.mono b (by decide : 1 ≤ 3) l)) r⟩

#print axioms deep
#print axioms covered
#print axioms classOf
end TreeThree.SingleSide
end
