import FamilyArity

/-! A finite list may supply several monochromatic obstructions of the same
colour. For reflection it suffices to retain one pure obstruction per colour.
Additional obstructions, even multicoloured ones, can be present. -/
namespace FamilyCover

variable {q : Nat}

open TreeResearch StandardTree
open BinaryNative (top)

def ContainsColour (xs : List (Tree q)) (k : Fin q) :=
  ∃ P∈xs, ∀v, P.colour v=k

def Covered (xs : List (Tree q)) := ∀k, ContainsColour xs k
def Avoids (xs : List (Tree q)) (T : Tree q) := ∀U∈xs, ¬Nonempty (Embedding U T)

def Properties (xs : List (Tree q)) (J : Nat) (F : Tree q → Tree 1) :=
    (∀T, (branches (top (F T))).length=J+1) ∧
    (∀T, (∀ x : Fin (F T).n, (branches (⟨F T,x⟩ : Point 1)).length≤J+3) ∧
      (F T).n≤(J+3)^(8*J^2)*T.n) ∧
    ∀S T, Avoids xs S → Avoids xs T → Nonempty (Embedding (F S) (F T)) → Nonempty (Embedding S T)

/-- Only the witnesses actually chosen for the colours need to fit J. -/
theorem boundedWitnesses {J : Nat} (large : 64≤J) (palette : q≤J) (xs : List (Tree q))
    (cover : ∀ k, ∃P∈xs, (∀ v, P.colour v=k) ∧ P.n≤J) :
    ∃F : Tree q→Tree 1, Properties xs J F := by
  let p (k : Fin q) := (cover k).choose
  have good (k : Fin q) : p k∈xs ∧ (∀v,(p k).colour v=k) ∧ (p k).n≤J := (cover k).choose_spec
  obtain ⟨root,cap,reflects⟩ := FamilyArity.nativeCompiler large palette p (fun k => (good k).2.1) (fun k => (good k).2.2)
  exact ⟨_,root,cap,fun S T sa ta => reflects S T (fun k => sa (p k) (good k).1) (fun k => ta (p k) (good k).1)⟩

theorem finiteList {J : Nat} (large : 64≤J) (palette : q≤J) (xs : List (Tree q))
    (cover : Covered xs) (small : ∀P∈xs, P.n≤J) :
    ∃F : Tree q→Tree 1, Properties xs J F := by
  apply boundedWitnesses large palette; intro k
  obtain ⟨P,h,mono⟩ := cover k
  exact ⟨P,h,mono,small P h⟩

def budget (xs : List (Tree q)) := max 64 (max q (xs.map Tree.n).sum)

theorem anyFiniteList (xs : List (Tree q)) (cover : Covered xs) :
    ∃F : Tree q→Tree 1, Properties xs (budget xs) F := by
  apply finiteList (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) xs cover
  intro P hp; exact Nat.le_trans (NativeChildren.memberBound (List.mem_map.mpr ⟨P,hp,rfl⟩))
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))

#print axioms boundedWitnesses
#print axioms anyFiniteList
end FamilyCover
