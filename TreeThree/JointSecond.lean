import TreeThree.JointCases

/-! If the second triple were the mixed row, the very next triple
would have to use two unmodified elongations. Its own residual can
then be replayed after the long preliminary play. -/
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

set_option exponentiation.threshold 1000

theorem pair (a : ∀ i, ¬ E (B k) (z i) ∧ E (J k) (z i)) (p : cost z ≤ 3*k+10) :
    ∃ M : Tree 1, E (J k) M ∧ ¬ E (B k) M ∧ M.n ≤ 3*k+10 ∧ Match z ![J k,J k,M] := by
  have size (i) : k+3 ≤ (z i).n := by
    rw [←UnaryWarm.jSize]
    exact ProfileTrees.mono (a i).2
  have rev (i) (s : (z i).n ≤ k+3) := TrioNext.reverse (a i).2
    (by rw [UnaryWarm.jSize]; have := size i; omega)
  have s := size 0
  have t := size 1
  have v := size 2
  unfold cost at p
  by_cases i : k+3 < (z 0).n
  · refine ⟨z 0,(a _).2,(a _).1,by omega,![2,0,1],by decide,?_⟩
    intro j
    rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
    · exact ProfileTrees.law.refl _
    · exact rev 1 (by omega)
    exact rev 2 (by omega)
  by_cases u : k+3 < (z 1).n
  · refine ⟨z 1,(a _).2,(a _).1,by omega,![0,2,1],by decide,?_⟩
    intro j
    rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
    · exact rev 0 (by omega)
    · exact ProfileTrees.law.refl _
    exact rev 2 (by omega)
  refine ⟨z 2,(a _).2,(a _).1,by omega,id,Function.injective_id,?_⟩
  intro j
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
  · exact rev 0 (by omega)
  · exact rev 1 (by omega)
  exact ProfileTrees.law.refl _

theorem out (eq : k = leaves-1) (opt : Opt Trio.initial Three (x::y::z::xs))
    (h : Both y ![B k,J k,J k]) : False := by
  have early : ([] : List Trio).length+2 < Trio.initial := by decide
  obtain ⟨all,a,b,price⟩ := data eq opt early
  have mark := marked eq opt early
  have bad : ¬ Match ![B k,J k,J k] z := fun e => b (TrioNext.law.trans h.1 e)
  obtain ⟨M,j,m,s,hz⟩ := pair (JointPack.pure all mark a bad) price
  have big : 6 ≤ k := by subst k; decide
  have pay : 10*(k+3) ≤ copies := by subst k; decide
  exact repeatCode eq (JointPack.plain big pay j m s) opt h.1 (room early) hz

theorem second (opt : Opt Trio.initial Three (x::y::xs)) :
    Both y (TwoRows.row false) := by
  obtain ⟨b,h⟩ := TwoRows.second opt
  cases b
  · exact h
  cases xs with
  | nil =>
    have ht : 42 ≤ Trio.initial := by decide
    have := BinaryDelay.reach ht
    have := BinaryDelay.length ht opt
    rw [List.length_cons,List.length_cons,List.length_nil] at this
    omega
  | cons z xs =>
    rw [TwoRows.arms] at h
    exact (out rfl opt h).elim

theorem answers (opt : Opt Trio.initial Three (x::y::xs)) (i : Fin 3) :
    Profile.Present Match (x::y::xs) (SixTests.question i) := by
  obtain ⟨a,b,c,_⟩ := TwoRows.answers opt
  rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i with rfl|rfl|rfl
  · exact a
  · exact b
  exact c.mpr (second opt)

#print axioms pair
#print axioms out
#print axioms second
#print axioms answers
end TreeThree.JointForce
end
