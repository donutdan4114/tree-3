import TreeThree.EPreludeDefs
import TreeThree.EChainCore
import TreeThree.OpeningFour
import TreeThree.Patterns

/-! Concrete checks linking the eight chain cases to the native model.
The forward and backward comparisons need only one embedding each. -/
namespace TreeThree.EInstances
open Small OpeningFour EChain EPrelude
open NativeBranches (real)
open Alphabet

def one (x : Obj) := Obj.one (fun _ : Fin 1 => x)
def two (x y : Obj) := Obj.one (fun i : Fin 2 => if i = 0 then x else y)
def three := Obj.one (fun _ : Fin 3 => .zero 0)

def forms : List Obj :=
  [.zero 3,one (.zero 2),one (one (.zero 1)),one (one (one (.zero 0))),
   three,one (two (.zero 0) (.zero 0)),two (.zero 0) (.zero 1),two (.zero 0) (one (.zero 0))]

def smallTarget := four .path 0 1 1 1

def Row (P Q : Bi) (a : Obj) :=
  E P (real (raw a)) ∧ E (real (encode false 0 a)) Q ∧
    (Q = smallTarget ∨ E (edge 1 0) Q)

private def test (P Q : Bi) (a : Obj) :=
  fits P (Patterns.realize (raw a)) && fits (Patterns.realize (encode false 0 a)) Q

private theorem reflect {P Q : Bi} {a : Obj} (h : test P Q a = true)
    (g : Q = smallTarget ∨ fits (edge 1 0) Q = true) : Row P Q a := by
  simp only [test,Bool.and_eq_true,fits_iff,Patterns.realize_eq] at h
  exact ⟨h.1,h.2,g.imp_right fits_iff.mp⟩

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem cases8 {P : Bi} (m : P ∈ chains) : ∃ Q ∈ targets, ∃ a, Row P Q a := by
  simp only [chains,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with h|h|h|h|h|h|h|h <;> subst P
  · exact ⟨targets[0],by apply List.getElem_mem,forms[0],reflect (by decide +kernel)
      (.inl rfl)⟩
  · exact ⟨targets[1],by apply List.getElem_mem,forms[1],reflect (by decide +kernel)
      (.inr (by decide +kernel))⟩
  · exact ⟨targets[2],by apply List.getElem_mem,forms[2],reflect (by decide +kernel)
      (.inr (by decide +kernel))⟩
  · exact ⟨targets[3],by apply List.getElem_mem,forms[3],reflect (by decide +kernel)
      (.inr (by decide +kernel))⟩
  · exact ⟨targets[4],by apply List.getElem_mem,forms[4],reflect (by decide +kernel)
      (.inr (by decide +kernel))⟩
  · exact ⟨targets[5],by apply List.getElem_mem,forms[5],reflect (by decide +kernel)
      (.inr (by decide +kernel))⟩
  · exact ⟨targets[6],by apply List.getElem_mem,forms[6],reflect (by decide +kernel)
      (.inr (by decide +kernel))⟩
  · exact ⟨targets[7],by apply List.getElem_mem,forms[7],reflect (by decide +kernel)
      (.inr (by decide +kernel))⟩

theorem fourTag : E smallTarget (real (tag 3)) := by
  rw [←Patterns.realize_eq]
  exact fits_iff.mp (by decide +kernel)

#print axioms cases8
#print axioms fourTag
end TreeThree.EInstances
