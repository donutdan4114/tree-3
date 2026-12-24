import TreeThree.JointExchange

/-! Every arm from index two up to index t-1 contains either the
upper star or the elongation of the smaller star. -/
noncomputable section
namespace TreeThree.JointForce
open TreeResearch
open ProfileTrees (E)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open TrioNext (Opt)
open StarWarm (A B J leaves)
open StarDelay (cut)
open StarSpare (High)
open MixOrder (Both)
open JointPack (Marked)
open MixedDelay (copies)
open JointWarm (Good CodeWith)
variable {k : Nat} {x y z u : Trio} {P M T U V : Tree 1} {xs pre : List Trio}

theorem first (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::xs)) :
    Both x ![B k,B k,A k] := by
  subst k
  exact StarOpening.first opt

theorem room (h : pre.length+2 < Trio.initial) : pre.length+2 < cut Trio.initial :=
  h.trans (StarDelay.room (by decide : 4 ≤ Trio.initial) le_rfl).1

theorem data (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::y::(pre++z::xs)))
    (early : pre.length+2 < Trio.initial) :
    High (A k) z ∧ ¬ Match ![B k,B k,A k] z ∧ ¬ Match y z ∧
    cost z ≤ 3*k+8+(pre.length+2) := by
  have suf := (TrioNext.Opt.suffix (pre:=x::y::pre) (tail:=z::xs) opt)
  have h := (suf.2.1 z (.head _)).2
  refine ⟨?_,fun e => h x (.head _) (TrioNext.law.trans (first eq opt).1 e),
    h y (.tail _ (.head _)),?_⟩
  · subst k
    exact StarHigh.high (pre:=x::y::pre) (x:=z) (xs:=xs) opt early
  subst k
  exact suf.1.1

theorem markedOf (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::y::(pre++z::xs)))
    (early : pre.length+2 < Trio.initial)
    (p : E P (B k) ∨ E P (J k)) (row : Match y ![P,J k,J k]) : Marked k z := by
  obtain ⟨all,a,_,size⟩ := data eq opt early
  intro i
  by_contra! bad
  obtain ⟨U,V,g⟩ := MixOrder.orient z i
  have kill (T L : Tree 1) (v : ¬ E (B k) T) (e : Both z ![z i,T,L]) : False := by
    have big : 6 ≤ k := by subst k; decide
    have h : Trio.initial = 3*k+8 := by subst k; decide
    have price : cost ![z i,T,L] ≤ 2*(3*k+8) := by
      change (z i).n+T.n+L.n ≤ _
      rw [←e.price]
      omega
    obtain ⟨I,c⟩ := JointQuiet.code big p (all i) bad.1 bad.2 v price
    exact add eq c opt row (room early) e.1
  by_cases u : E (B k) U
  · by_cases v : E (B k) V
    · apply a
      apply TrioNext.law.trans _ g.2
      refine ⟨![1,2,0],by decide,?_⟩
      intro j
      rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
      · exact u
      · exact v
      exact all i
    apply kill V U v
    exact ⟨(TrioNext.law.trans g.1 (MixOrder.either (ProfileTrees.law.refl _)
      (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩))), TrioNext.law.trans (MixOrder.either (ProfileTrees.law.refl _)
        (.inr ⟨ProfileTrees.law.refl _,ProfileTrees.law.refl _⟩)) g.2⟩
  exact kill U V u g

theorem marked (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::y::(pre++z::xs)))
    (early : pre.length+2 < Trio.initial) : Marked k z := by
  obtain ⟨b,h⟩ := TwoRows.second opt
  rw [TwoRows.arms] at h
  subst k
  cases b
  · exact markedOf rfl opt early (.inr (ProfileTrees.law.refl _)) h.1
  exact markedOf rfl opt early (.inl (ProfileTrees.law.refl _)) h.1

#print axioms marked
end TreeThree.JointForce
end
