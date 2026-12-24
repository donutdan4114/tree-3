import TreeThree.SixTable

/-! Recover the second move from three fixed omission questions. -/
noncomputable section
namespace TreeThree.SixTests
open TreeResearch
open ProfileTrees (E)
open StarWarm (A B X J leaves)
open RayShape (bush bushSize up upSize)
open QuadPhase (Trio Match cost)
open TrioMore (Three)
open TrioNext (Opt)
open SixList (Index row)
variable {k : Nat} {r : Index} {i j : Fin 3} {x y : Trio} {xs : List Trio}

def question (j : Fin 3) := ask (leaves-1) (target j)

theorem ready (j : Fin 3) : Three (question j) ∧ cost (question j) = Trio.initial + 2 := by
  have generic (k : Nat) (hk : 6 ≤ k) :
      Three (ask k (target j)) ∧ cost (ask k (target j)) = 3*k+8+2 := by
    have x := MixedWarm.kitX hk
    have mx := x.ms
    have my := x.ns
    have u : (up (J k)).n = k+4 := by rw [upSize,x.ns]; omega
    have a : (B k).n = k+3 := by rw [B,bushSize]; omega
    have z : (bush (k+3)).n = k+4 := by rw [bushSize]; omega
    have high : ∀ i : Fin 5, 3 ≤ (arm k i.succ).n := by
      intro i
      rcases (by decide : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i with
        rfl|rfl|rfl|rfl|rfl
      · exact (show 3 ≤ k+3 by omega).trans a.ge
      · exact (show 3 ≤ k+3 by omega).trans x.ms.ge
      · exact (show 3 ≤ k+3 by omega).trans x.ns.ge
      · exact (show 3 ≤ k+4 by omega).trans z.ge
      exact (show 3 ≤ k+4 by omega).trans u.ge
    refine ⟨fun i => high (target j i),?_⟩
    rcases (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j with rfl|rfl|rfl
    · change (bush (k+3)).n+(X k).n+(J k).n = _
      omega
    · change (B k).n+(X k).n+(up (J k)).n = _
      omega
    change (bush (k+3)).n+(J k).n+(J k).n = _
    omega
  exact generic (leaves-1) (by decide)

theorem rowEq (r : Index) : row r = put (leaves-1) (source r) := by
  let rows (d : Nat) : Index → Trio
    | .inl i => StarList.arm d ∘ StarList.seven (MixedList.keep i.succ)
    | .inr i => ![bush d, StarList.arm d i.succ, StarList.arm (d+1) 0]
  have eq (r : Index) : row r = rows leaves r := by cases r <;> rfl
  rw [eq]
  have generic (k : Nat) : rows (k+1) r = put k (source r) := by
    funext i
    rcases (by decide : ∀ r : Index, r=.inl 0 ∨ r=.inl 1 ∨ r=.inl 2 ∨ r=.inl 3 ∨
      r=.inr 0 ∨ r=.inr 1) r with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  exact generic (leaves-1)

theorem free (j : Fin 3) : ¬ Match StarChoice.candidate (question j) := by
  have aux (k : Nat) : OpeningSix.stars (k+2) (k+1) = put k ![1,1,0] := by
    funext i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  have eq : StarChoice.candidate = put (leaves-1) ![1,1,0] := aux _
  rw [eq]
  exact fun h => outside j ((link (by decide : 6 ≤ leaves-1) _ _).mp h)

def Result (xs : List Trio) (j : Fin 3) := ¬ Profile.Present Match xs (question j)

theorem response (opt : Opt Trio.initial Three (x::y::xs)) (h : MixOrder.Both y (row r))
    (j : Fin 3) : Result (x::y::xs) j ↔ answers r j = true := by
  have e := (link (by decide : 6 ≤ leaves-1) (source r) (target j)).trans (lookup r j)
  rw [←rowEq] at e
  have no : ¬ Match x (question j) :=
    fun g => free j (TrioNext.law.trans (StarOpening.first opt).2 g)
  rw [Result,Second.selected opt (ready j).1 (ready j).2, and_iff_right no, not_not]
  exact (show Match y (question j) ↔ Match (row r) (question j) from
    ⟨TrioNext.law.trans h.2,TrioNext.law.trans h.1⟩).trans e

theorem determine (opt : Opt Trio.initial Three (x::y::xs)) :
    ∃! r, ∀ j, Result (x::y::xs) j ↔ answers r j = true := by
  obtain ⟨r,h⟩ := SixList.second opt
  refine ⟨r,response opt h,?_⟩
  intro s e
  apply distinct
  intro j
  exact Bool.eq_iff_iff.mpr ((e j).symm.trans (response opt h j))

theorem recover (opt : Opt Trio.initial Three (x::y::xs)) (r : Index)
    (bits : ∀ j, Result (x::y::xs) j ↔ answers r j = true) :
    MixOrder.Both y (row r) := by
  obtain ⟨s,h⟩ := SixList.second opt
  have eq := (determine opt).unique (response opt h) bits
  exact eq ▸ h

theorem same {x' y' : Trio} {ys : List Trio}
    (opt : Opt Trio.initial Three (x::y::xs)) (other : Opt Trio.initial Three (x'::y'::ys))
    (bits : ∀ j, Result (x::y::xs) j ↔ Result (x'::y'::ys) j) : MixOrder.Both y y' := by
  obtain ⟨r,h⟩ := SixList.second opt
  have h' := recover other r (fun j => (bits j).symm.trans (response opt h j))
  exact ⟨TrioNext.law.trans h.1 h'.2,TrioNext.law.trans h'.1 h.2⟩

#print axioms determine
#print axioms recover
#print axioms same
#print axioms ready
#print axioms rowEq
#print axioms free
#print axioms response
end TreeThree.SixTests
end
