import TreeThree.OneCoverOpen

/-! The remaining uppers reduce to the minimum if every cover
embeds in each nonminimal upper. Chains are one instance. -/
noncomputable section
namespace TreeThree.OneCover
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

def Dominates (L : Tree 1) (P : Tree 1 → Prop) :=
  ∀ {W U}, LeastUpper.Cover L P W → P U → L.n < U.n → E W U

theorem chain (order : ∀ {W U}, P W → P U → W.n ≤ U.n → E W U) :
    Dominates L P := fun {_ _} w u sz => order w.1 u (w.2.le.trans sz)

theorem fixed (a : Class k L P) (dom : Dominates L P) (w : LeastUpper.Cover L P W) :
    Game k (fun U => P U ∧ ¬ E W U) = Fixed k L := by
  funext x
  apply propext
  constructor
  · rintro ⟨U,T,V,h,⟨u,m⟩,t,v⟩
    have l := (a.good u).2
    have le := le_of_not_gt (fun e => m (dom w u e))
    have r := TrioNext.reverse l (le_antisymm (ProfileTrees.mono l) le)
    exact ⟨T,V,⟨TrioNext.law.trans h.1 (MixOrder.vec r (ProfileTrees.law.refl _)
      (ProfileTrees.law.refl _)),TrioNext.law.trans (MixOrder.vec l (ProfileTrees.law.refl _)
      (ProfileTrees.law.refl _)) h.2⟩,t,v⟩
  rintro ⟨T,V,g,t,v⟩
  exact ⟨L,T,V,g,⟨a.base,noSmall (by rw [w.2]; omega)⟩,t,v⟩

theorem row (eq : k = leaves-1) (a : Class k L P) (dom : Dominates L P)
    (budget : s = L.n+2*(k+3)+1) (big : Enough k s) (opt : Opt s (Game k P) xs) :
    ∃ x tail W, xs = x::tail ∧ LeastUpper.Cover L P W ∧ Both x ![W,J k,J k] ∧
      Opt (s+1) (Fixed k L) tail ∧
      Trio.Maximum (MiddleCut.Pairs k) (3*(k+3)+2) tail.length := by
  obtain ⟨x,tail,W,rfl,w,g,h⟩ := reduce eq a budget big opt
  rw [fixed a dom w] at h
  have hk : 6 ≤ k := by subst k; decide
  refine ⟨_,_,_,rfl,w,g,h,?_⟩
  rw [LeastUpper.pairsEq hk]
  exact LeastUpper.fixedMaximum a.top (MiddleCut.bTop hk)
    ⟨⟨_,h.1,h.2.1,rfl⟩,h.2.2⟩ (by rw [bSize]; omega)

theorem length (eq : k = leaves-1) (a : Class k L P) (dom : Dominates L P)
    (budget : s = L.n+2*(k+3)+1) (small : s ≤ 8*(k+3))
    (m : Trio.Maximum (Game k P) s n) :
    ∃ r, n = r+1 ∧ Trio.Maximum (MiddleCut.Pairs k) (3*(k+3)+2) r := by
  obtain ⟨xs,p,h,rfl⟩ := m.1
  obtain ⟨x,tail,W,rfl,_,_,_,b⟩ := row eq a dom budget (enough eq small) (TrioNext.ofMaximum m p h rfl)
  exact ⟨_,List.length_cons,b⟩

#print axioms chain
#print axioms fixed
#print axioms row
#print axioms length
end TreeThree.OneCover
end
