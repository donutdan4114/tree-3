import FamilyCover
import ColourOpening

namespace FamilyMissingColour
open TreeResearch StandardTree
open NativeBranches (real graft)
open BinaryNative (top)
open FamilyClassify (Patterns Source miss regular)
open ColourOpening (single)

def forbidden : List (Tree 2) := [single 0]
def allOne (T : Tree 2) := ∀x, T.colour x=1

theorem noOneCut : ¬FamilyCover.ContainsColour forbidden 1 := by
  rintro ⟨P,h,pure⟩
  have eq : P=single (0 : Fin 2) := by simpa [forbidden] using h
  subst P; have same := pure (⟨0,by decide⟩ : Fin 1)
  exact (by decide : (0 : Fin 2)≠1) same

theorem survives {T : Tree 2} (only : allOne T) : FamilyCover.Avoids forbidden T := by
  intro U m h
  have eq : U=single (0 : Fin 2) := by simpa [forbidden] using m
  subst U
  obtain ⟨x,zero⟩ := (ColourOpening.hit _ _).mp h
  exact (by decide : (1 : Fin 2)≠0) ((only x).symm.trans zero)

/-- Every possible pure replacement of the missing colour would exclude an
actual survivor, namely that replacement itself. -/
theorem surrogateChangesResidual (P : Tree 2) (pure : allOne P) :
    ∃ T, FamilyCover.Avoids forbidden T ∧ Nonempty (Embedding P T) :=
  ⟨P,survives pure,⟨⟨id,fun h => h,fun _ => rfl,fun _ _ => rfl⟩⟩⟩

def blueLeaf := graft (1 : Fin 2) (d:=0) Fin.elim0
def star (n : Nat) := graft (1 : Fin 2) (fun _ : Fin n => blueLeaf)
private theorem leafColour (a : NativeBranches.Address) : blueLeaf.colour a=1 := by
  cases a <;> simp [blueLeaf,graft]
theorem starColour (n : Nat) : allOne (real (star n)) := by
  intro x; change (star n).colour (NativeBranches.address (star n) x)=1
  cases NativeBranches.address (star n) x with
  | nil => rfl
  | cons j a => simp only [star,graft]; split <;> first | exact leafColour _ | rfl

noncomputable def fallback : Patterns 2 := fun _ => top (single 0)

/-- If the colour-0 obstruction is used also at a colour-1 root, every child
is classified as regular. The number of regular children is unbounded even
though the only genuine forbidden pattern has one vertex. -/
theorem unboundedRegular (n : Nat) :
    FamilyCover.Avoids forbidden (real (star n)) ∧
    (regular fallback (top (real (star n)))).length=n ∧
    (branches (Source fallback (top (real (star n))))).length=0 := by
  let t := top (real (star n))
  have small : (branches (Source fallback t)).length=0 := by
    have b := NativeChildren.atMost (Source fallback t)
    change (branches (Source fallback t)).length<NativeChildren.mass (top (single (0 : Fin 2))) at b
    rw [NativeChildren.full] at b; change _<1 at b; omega
  have empty (i : Branch (Source fallback t)) : False := by
    have h := (NativeChildren.index (Source fallback t) i).isLt
    omega
  have all (j : Branch t) : miss fallback t j=none := by
    unfold miss; split
    · rename_i ex; obtain ⟨i,_⟩ := ex; exact (empty i).elim
    · rfl
  have eq : regular fallback t=branches t := by
    unfold regular; apply List.filter_eq_self.mpr; intro j _; rw [all]; rfl
  exact ⟨survives (starColour n),eq ▸ FamilyArity.rootCount 1 (fun _ : Fin n => blueLeaf),small⟩

#print axioms noOneCut
#print axioms surrogateChangesResidual
#print axioms unboundedRegular
end FamilyMissingColour
