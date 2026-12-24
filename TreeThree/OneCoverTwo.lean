import TreeThree.OneCoverRow

/-! At excess two, split above L and then use the single-cover rule
in the part strictly above L. This includes the two consecutive
chain steps required after an early branching upper. -/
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

open LeastUpper (Domain Cover First Last)

def AboveBase (L : Tree 1) (P : Tree 1 → Prop) (U : Tree 1) := P U ∧ L.n < U.n

theorem first (a : Domain k L P) : First k L P = Game k (AboveBase L P) := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨W,T,V,g,w,t,v⟩,h⟩
    exact ⟨W,T,V,g,⟨w,(LeastUpper.high a g w t v).mp h⟩,t,v⟩
  rintro ⟨W,T,V,g,⟨w,z⟩,t,v⟩
  exact ⟨⟨W,T,V,g,w,t,v⟩,(LeastUpper.high a g w t v).mpr z⟩

theorem nextClass (a : Domain k L P) (dom : Dominates L P)
    (w : Cover L P W) (u : Cover W P U) : Class k W (AboveBase L P) where
  base := ⟨w.1,by rw [w.2]; omega⟩
  some := ⟨U,⟨u.1,by rw [u.2,w.2]; omega⟩,u.2⟩
  good := fun h => ⟨(a.good h.1).1,dom w h.1 h.2⟩

theorem twoRows (eq : k = leaves-1) (a : Domain k L P) (dom : Dominates L P)
    (w : Cover L P W) (u : Cover W P U) (dom' : Dominates W (AboveBase L P))
    (budget : s = L.n+2*(k+3)+2) (opt : Opt s (Game k P) xs) :
    ∃ x ts vs Z, xs = (x::ts)++vs ∧ Cover W (AboveBase L P) Z ∧ Both x ![Z,J k,J k] ∧
      Opt (s+1) (Fixed k W) ts ∧ Opt (s+1+ts.length) (Fixed k L) vs ∧
      Trio.Maximum (MiddleCut.Pairs k) (3*(k+3)+2) ts.length ∧
      Trio.Maximum (MiddleCut.Pairs k) (3*(k+3)+3+ts.length) vs.length := by
  have hk : 6 ≤ k := by subst k; decide
  obtain ⟨pre,vs,rfl,b,c,_⟩ := LeastUpper.split eq a (.inl ⟨budget.ge,_,w⟩) opt
  rw [first a] at b
  rw [LeastUpper.lastEq a] at c
  have bound := a.small
  obtain ⟨x,ts,Z,rfl,z,g,h,m⟩ := row eq (nextClass a dom w u) dom'
    (by rw [w.2]; omega) (enough eq (by omega)) b
  rw [List.length_cons,show s+(ts.length+1) = s+1+ts.length by omega] at c
  refine ⟨_,_,_,_,rfl,z,g,h,c,m,?_⟩
  rw [LeastUpper.pairsEq hk]
  exact LeastUpper.fixedMaximum a.top (MiddleCut.bTop hk)
    ⟨⟨_,c.1,c.2.1,rfl⟩,c.2.2⟩ (by rw [bSize]; omega)

theorem twoLength (eq : k = leaves-1) (a : Domain k L P)
    (order : ∀ {W U}, P W → P U → W.n ≤ U.n → E W U)
    (w : Cover L P W) (u : Cover W P U)
    (budget : s = L.n+2*(k+3)+2) (m : Trio.Maximum (Game k P) s n) :
    ∃ r q, n = 1+r+q ∧ Trio.Maximum (MiddleCut.Pairs k) (3*(k+3)+2) r ∧
      Trio.Maximum (MiddleCut.Pairs k) (3*(k+3)+3+r) q := by
  obtain ⟨xs,p,h,rfl⟩ := m.1
  have d : Dominates W (AboveBase L P) :=
    chain (fun {_ _} b c => order b.1 c.1)
  obtain ⟨x,ts,vs,Z,rfl,_,_,_,_,l,r⟩ := twoRows eq a (chain order) w u d budget
    (TrioNext.ofMaximum m p h rfl)
  exact ⟨_,_,by rw [List.length_append,List.length_cons]; omega,l,r⟩

#print axioms first
#print axioms nextClass
#print axioms twoRows
#print axioms twoLength
end TreeThree.OneCover
end
