import FiniteUncovered
import FamilyArity

namespace FiniteUncoveredNative
open TreeResearch StandardTree NativeChildren FamilyCover
open NativeBranches (real Enters)
open NativeComb (Mono)
open CompilerMarkers (marker)

def BoundedReflection {q : Nat} (cuts : List (Tree q)) (d C : Nat)
    (F : Tree q → Tree 1) : Prop :=
  (∀ T, Avoids cuts T → (F T).n ≤ C*T.n) ∧
  (∀ T, Avoids cuts T → ∀v : Fin (F T).n, (branches (⟨F T,v⟩ : Point 1)).length ≤ d) ∧
  ∀ S T, Avoids cuts S → Avoids cuts T →
    Nonempty (Embedding (F S) (F T)) → Nonempty (Embedding S T)

/-- Any missing pure colour makes degree-bounded, linear-size reflection impossible,
even if the two numerical bounds can depend arbitrarily on the forbidden family. -/
theorem impossible {q d C : Nat} (cuts : List (Tree q)) (c : Fin q)
    (miss : ¬ContainsColour cuts c) (F : Tree q → Tree 1) (laws : BoundedReflection cuts d C F) :
    False := by
  let code (T : Tree q) : Mono := NativeAddresses.present (F T)
  obtain ⟨size,deg,reflects⟩ := laws
  apply FiniteUncovered.impossible cuts c miss code (C:=C) (d:=d)
  · intro T ht
    change (NativeAddresses.present (F T)).nodes.length ≤ _
    rw [NativeAddresses.size]
    exact size T ht
  · intro T ht hit
    obtain ⟨_,g,_,_⟩ := NativeAddresses.isomorphism (F T)
    obtain ⟨m⟩ := (NativeBranches.exact ..).mp hit
    exact FamilyArity.noNativeStar (deg T ht) ⟨g.comp m⟩
  · intro S T hs ht cmp
    obtain ⟨f,_,_,_⟩ := NativeAddresses.isomorphism (F S)
    obtain ⟨_,g,_,_⟩ := NativeAddresses.isomorphism (F T)
    obtain ⟨m⟩ := (NativeBranches.exact ..).mp cmp
    exact reflects S T hs ht ⟨g.comp (m.comp f)⟩

/-- Classification for every finite obstruction list. Degree and size
are required only on survivors; F need not preserve positive comparisons. -/
theorem classification {q : Nat} (cuts : List (Tree q)) :
    (∃ d C : Nat, ∃ F : Tree q → Tree 1, BoundedReflection cuts d C F) ↔ Covered cuts := by
  constructor
  · rintro ⟨d,C,F,h⟩ c
    exact Classical.byContradiction (fun miss => impossible cuts c miss F h)
  · intro all
    obtain ⟨F,_,cap,refl⟩ := anyFiniteList cuts all
    exact ⟨budget cuts+3,(budget cuts+3)^(8*(budget cuts)^2),F,
      (fun T _ => (cap T).2),(fun T _ => (cap T).1),refl⟩

#print axioms impossible
#print axioms classification
end FiniteUncoveredNative
