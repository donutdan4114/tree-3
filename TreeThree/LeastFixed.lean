import TreeThree.LeastOffer

/-! After a least-upper cut, the remaining part is always the
same pair problem, up to the known change in the cost of its frame. -/
noncomputable section
namespace TreeThree.LeastUpper
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush bushSize up upIn upSize)
open StarWarm (B J leaves noSmall)
open UnaryWarm (bSize jSize cost3)
open QuadPhase (Trio Match Play cost)
open TrioMore (Three)
open TrioNext (Opt Live)
open MixOrder (Both)
open MarkedCut (Product top mid Later)
variable {k s r t : Nat} {L C D W T V U : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}
variable {P : Tree 1 → Prop}

def Fixed (k : Nat) (L : Tree 1) (x : Trio) :=
  ∃ T V, Both x ![L,T,V] ∧ mid k T ∧ mid k V

theorem lastEq (a : Domain k L P) : Last k L P = Fixed k L := by
  funext x
  apply propext
  constructor
  · intro h
    obtain ⟨T,V,g,t,v,_⟩ := h.orient a
    exact ⟨_,_,g,t,v⟩
  rintro ⟨_,_,g,t,v⟩
  exact literal a g t v

theorem pairsEq (hk : 6 ≤ k) : MiddleCut.Pairs k = Fixed k (B k) := by
  funext x
  apply propext
  constructor
  · intro h
    obtain ⟨T,V,g,t,v,_⟩ := h.orient
    exact ⟨_,_,g,t,v⟩
  rintro ⟨_,_,g,t,v⟩
  exact MiddleCut.literal hk g t v

theorem fixedTransfer (u : top k U) (play : Play s xs) (all : ∀ x ∈ xs, Fixed k L x)
    (fee : s+U.n ≤ t+L.n) :
    ∃ ys, Play t ys ∧ (∀ x ∈ ys, Fixed k U x) ∧ ys.length = xs.length ∧
      ∀ p ∈ ys, ∃ x ∈ xs, ∃ T V, Both x ![L,T,V] ∧ mid k T ∧ mid k V ∧ p = ![U,T,V] := by
  induction xs generalizing s t with
  | nil => exact ⟨[],trivial,by simp,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨T,V,g,m,v⟩ := all x (.head _)
    obtain ⟨ys,p,h,l,a⟩ := ih (s:=s+1) (t:=t+1) play.2.2
      (fun z i => all z (.tail _ i)) (by omega)
    refine ⟨![U,T,V]::ys,⟨?_,?_,p⟩,List.forall_mem_cons.mpr
      ⟨⟨_,_,⟨TrioNext.law.refl _,TrioNext.law.refl _⟩,m,v⟩,h⟩,by simp [l],?_⟩
    · have e := play.1
      rw [g.price] at e
      rw [cost3]
      omega
    · intro q i e
      obtain ⟨y,n,A,B',j,t',v',rfl⟩ := a q i
      exact play.2.1 y n (g.wrap j (ProfileTrees.law.refl _) ((MarkedCut.order u t' v').mp e).2)
    intro q i
    rcases List.mem_cons.mp i with rfl|i
    · exact ⟨x,.head _,T,V,g,m,v,rfl⟩
    obtain ⟨y,j,b⟩ := a _ i
    exact ⟨y,.tail _ j,b⟩

theorem fixedMaximum (w : top k L) (u : top k U)
    (m : Trio.Maximum (Fixed k L) s r) (fee : s+U.n = t+L.n) :
    Trio.Maximum (Fixed k U) t r := by
  obtain ⟨xs,p,a,l⟩ := m.1
  obtain ⟨ys,q,b,h,_⟩ := fixedTransfer u p a fee.le
  refine ⟨⟨_,q,b,h.trans l⟩,?_⟩
  intro zs z g
  obtain ⟨vs,play,all,len,_⟩ := fixedTransfer w z g fee.ge
  exact len ▸ m.2 vs play all

theorem length (eq : k = leaves-1) (dom : Domain k L P) (ready : Ready k L P s)
    {n : Nat} (m : Trio.Maximum (Game k P) s n) :
    ∃ a b, n = a+b ∧ Trio.Maximum (First k L P) s a ∧
      Trio.Maximum (MiddleCut.Pairs k) (s+a-L.n+(k+3)) b ∧ 2^(1000*Trio.initial) ≤ a := by
  obtain ⟨xs,p,h,rfl⟩ := m.1
  obtain ⟨pre,tail,rfl,l,r,z⟩ := split eq dom ready (TrioNext.ofMaximum m p h rfl)
  have hk : 6 ≤ k := by subst k; decide
  have fee : L.n ≤ s := by
    rcases ready with ⟨u,_⟩|⟨u,_⟩ <;> omega
  refine ⟨pre.length,tail.length,List.length_append,⟨⟨_,l.1,l.2.1,rfl⟩,l.2.2⟩,?_,z⟩
  rw [lastEq dom] at r
  rw [pairsEq hk]
  exact fixedMaximum dom.top (MiddleCut.bTop hk)
    ⟨⟨_,r.1,r.2.1,rfl⟩,r.2.2⟩ (by rw [bSize]; omega)

#print axioms lastEq
#print axioms pairsEq
#print axioms fixedTransfer
#print axioms fixedMaximum
#print axioms length
end TreeThree.LeastUpper
end
