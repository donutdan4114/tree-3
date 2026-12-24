import TreeThree.MiddleEnd

/-! The entire suffix after the strict upper product can be used
for insertion. Neither free target needs a bound of its own. -/
noncomputable section
namespace TreeThree.MiddleCut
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
variable {k s r : Nat} {C D W T V : Tree 1} {x y z p : Trio}
  {pre xs ys ws : List Trio}

theorem never (a : ¬ E (B k) T) (b : ¬ E (B k) V) :
    ¬ Raised k ![B k,T,V] := by
  rintro ⟨i,e,l⟩
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact Nat.lt_irrefl (B k).n l
  · exact a e
  exact b e

theorem forcedAt (eq : k = leaves-1) (a : ¬ E (B k) T) (b : ¬ E (B k) V)
    (opt : Opt Trio.initial Three (x::y::(pre++xs))) (hi : ∀ z ∈ pre, Raised k z)
    (ok : Three p) (sub : Match p ![B k,T,V]) (size : cost p ≤ Trio.initial+2+pre.length) :
    Profile.Present Match xs p := by
  have hk : 6 ≤ k := by subst k; decide
  have suffix := TrioNext.Opt.suffix (pre:=x::y::pre) (tail:=xs) opt
  apply suffix.maxed.initial TrioNext.law _ (by rw [List.length_cons,List.length_cons]; omega)
  refine ⟨ok,?_⟩
  intro u m e
  have into := TrioNext.law.trans e sub
  rcases List.mem_cons.mp m with rfl|m
  · have two := (DoubleStar.two k).map (TrioNext.law.trans (JointForce.first eq opt).2 into)
    obtain ⟨i,j,ne,l,r⟩ := two
    have only (i) (h : E (B k) (![B k,T,V] i)) : i = 0 := by
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
      · rfl
      · exact (a h).elim
      exact (b h).elim
    exact ne ((only i l).trans (only j r).symm)
  rcases List.mem_cons.mp m with rfl|m
  · have all : StarSpare.High (J k) ![J k,J k,J k] := JointWarm.allJ k
    exact (bTop hk).2 (all.map (TrioNext.law.trans (JointForce.monoRow eq opt).2 into) 0)
  exact never a b ((hi _ m).map into)

theorem forced (eq : k = leaves-1) (a : ¬ E (B k) T) (b : ¬ E (B k) V)
    (opt : Opt Trio.initial Three (x::y::xs))
    (ok : Three p) (sub : Match p ![B k,T,V])
    (size : cost p ≤ Trio.initial+2+2^(1000*Trio.initial)) :
    Profile.Present Match (xs.drop (2^(1000*Trio.initial))) p := by
  obtain ⟨pre,ps,tail,rfl,h,_,_,len⟩ := stages eq opt
  rw [List.append_assoc] at opt ⊢
  obtain ⟨u,m,l,r⟩ := forcedAt eq a b (pre:=pre) opt (fun z n => (h.2.1 z n).2)
    ok sub (size.trans (Nat.add_le_add_left len _))
  refine ⟨u,?_,l,r⟩
  rw [List.drop_append_of_le_length len]
  exact List.mem_append_right _ m

#print axioms never
#print axioms forcedAt
#print axioms forced
end TreeThree.MiddleCut
end
