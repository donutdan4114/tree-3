import TreeThree.GoucherShape
import TreeThree.Patterns

/-! The fixed first seven moves and their separation from the two
families of continuations. -/
namespace TreeThree.GoucherPre
open FundingShapes NativeBranches GoucherShape
open NativeComb (Mono)

private def fits (S T : Bi) := Alphabet.fits (Patterns.realize S) (Patterns.realize T)

private theorem fits_iff (S T : Bi) : fits S T = true ↔ Enters S T := by
  rw [fits,Alphabet.fits_iff,Patterns.realize_eq,Patterns.realize_eq]
  exact (NativeBranches.exact S T).symm

private def check : Nat → List Bi → Bool
  | _,[] => true
  | n,S::ss => decide (S.nodes.length ≤ n) && ss.all (fun T => !(fits S T)) && check (n+1) ss

private theorem checked {n : Nat} {xs : List Bi} (h : check n xs = true) :
    TreeResearch.TreeLegal n (xs.map real) := by
  induction xs generalizing n with
  | nil => trivial
  | cons S xs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    refine ⟨h.1.1,?_,ih h.2⟩
    intro T mem e
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
    have no := h.1.2 t ht
    rw [(fits_iff _ _).mpr ((NativeBranches.exact ..).mpr e)] at no
    contradiction

set_option maxHeartbeats 1000000 in
theorem initial : TreeResearch.TreeLegal 2 (pre.map real) :=
  checked (xs:=pre) (by decide +kernel)

/-- Add the only two proper tails needed when the initial green run
can use one or both of the green roots of a crown. -/
private def tests := stem C 1 (leaf B) :: stem C 2 (leaf B) :: pre

private def blue (T : Bi) := T.nodes.any (fun u => decide (T.colour u = B))

private theorem blueAt {T : Bi} (mem : T ∈ tests) : ∃ u ∈ T.nodes, T.colour u = B := by
  have all : tests.all blue = true := by decide +kernel
  have h := List.all_eq_true.mp all T mem
  simpa only [blue,List.any_eq_true,decide_eq_true_eq] using h

theorem containsB {T : Bi} (mem : T ∈ pre) : ∃ i, (real T).colour i = B := by
  obtain ⟨u,hu,c⟩ := blueAt (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
  exact ⟨number T u hu, (congrArg T.colour (numberSpec T u hu)).trans c⟩

private theorem avoidKid {a b : Nat} {X : Mono} {T : Bi} (mem : T ∈ tests)
    (i : Fin (a+b+1)) : ¬Enters T (kids a b X i) := by
  have safe : tests.all (fun S => !(fits S long) && !(fits S (leaf B))) = true :=
    by decide +kernel
  have no : (!(fits T long)) = true ∧ (!(fits T (leaf B))) = true := by
    simpa only [Bool.and_eq_true] using (List.all_eq_true.mp safe T mem)
  unfold kids
  split
  · intro e
    have n := no.1
    rw [(fits_iff ..).mpr e] at n
    contradiction
  split
  · intro e
    have n := no.2
    rw [(fits_iff ..).mpr e] at n
    contradiction
  · rintro ⟨e⟩
    obtain ⟨u,hu,c⟩ := blueAt mem
    have eq : C = B := (e.label (u:=u) hu).trans c
    contradiction

private theorem shape {T : Bi} (mem : T ∈ pre) :
    (∃ n : Nat, ∃ S : Fin n → Bi, T = graft B S) ∨ T = stem C 3 (leaf B) := by
  simp only [pre,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨1,_,rfl⟩
  · exact Or.inl ⟨2,_,rfl⟩
  · exact Or.inl ⟨1,_,rfl⟩
  · exact Or.inl ⟨1,_,rfl⟩
  · exact Or.inl ⟨1,_,rfl⟩
  · exact Or.inl ⟨1,_,rfl⟩
  · exact Or.inr rfl

private theorem avoidTwo {a b : Nat} {X : Mono} :
    ¬Enters (stem C 2 (leaf B)) (body a b X) := by
  intro e
  rcases (constructorLaw ..).mp e with ⟨_,f,_,children⟩|⟨j,dive⟩
  · exact avoidKid (T:=stem C 1 (leaf B)) (by simp [tests]) (f 0) (children 0)
  · exact avoidKid (T:=stem C 2 (leaf B)) (by simp [tests]) j dive

theorem avoidBody {a b : Nat} {X : Mono} {T : Bi} (mem : T ∈ pre) :
    ¬Enters T (body a b X) := by
  intro e
  have safe : T ∈ tests := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
  rcases shape mem with ⟨n,S,rfl⟩|rfl
  · rcases (constructorLaw ..).mp e with ⟨eq,_⟩|⟨j,dive⟩
    · contradiction
    · exact avoidKid safe j dive
  · rcases (constructorLaw ..).mp e with ⟨_,f,_,children⟩|⟨j,dive⟩
    · exact avoidKid (T:=stem C 2 (leaf B)) (by simp [tests]) (f 0) (children 0)
    · exact avoidKid safe j dive

theorem avoidCrown {a b : Nat} {X : Mono} {T : Bi} (mem : T ∈ pre) :
    ¬Enters T (crown a b X) := by
  intro e
  rcases shape mem with ⟨n,S,rfl⟩|rfl
  · rcases (constructorLaw ..).mp e with ⟨eq,_⟩|⟨_,dive⟩
    · contradiction
    · exact avoidBody mem dive
  · rcases (constructorLaw ..).mp e with ⟨_,_,_,children⟩|⟨_,dive⟩
    · exact avoidTwo (children 0)
    · exact avoidBody mem dive

#print axioms initial
#print axioms avoidBody
#print axioms avoidCrown

end TreeThree.GoucherPre

