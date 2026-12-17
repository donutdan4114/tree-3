import NativeChildren
import CompilerCore

namespace PairClassify
open StandardTree NativeChildren
abbrev Patterns := Fin 2 → Point 2

def colour (p : Point 2) := p.tree.colour p.root
noncomputable def pairMass (P : Patterns) := mass (P 0)+mass (P 1)
noncomputable def level (P : Patterns) := 3*pairMass P
def Pure (P : Patterns) := ∀ k x, Anc (P k).tree (P k).root x → (P k).tree.colour x=k
def Fits (J : Nat) (P : Patterns) := ∀ k, mass (P k)≤J
def Avoid (P : Patterns) (t : Point 2) := ∀ k, ¬Below (P k) t
abbrev Source (P : Patterns) (t : Point 2) := P (colour t)

def replace (P : Patterns) (k : Fin 2) (i : Branch (P k)) (l : Fin 2) : Point 2 :=
  if l=k then pointAt (P k) i else P l

theorem replacePure {P : Patterns} (pureP : Pure P) (k : Fin 2) (i : Branch (P k)) :
    Pure (replace P k i) := by
  intro l
  by_cases eq : l=k
  · subst l; rw [show replace P k i k=pointAt (P k) i by simp [replace]]
    intro x hx; exact pureP k x (trans i.property.1 hx)
  · rw [show replace P k i l=P l by simp [replace,eq]]; exact pureP l

theorem replaceFits {P : Patterns} (size : Fits J P) (k : Fin 2) (i : Branch (P k)) :
    Fits J (replace P k i) := by
  intro l
  by_cases eq : l=k
  · subst l; simpa [replace] using Nat.le_trans (Nat.le_of_lt (smaller _ i)) (size k)
  · simpa [replace,eq] using size l

theorem replaceDrop (P : Patterns) (k : Fin 2) (i : Branch (P k)) :
    level (replace P k i)+3≤level P := by
  have lt := smaller _ i
  have bound := k.isLt
  by_cases h : k=0
  · subst k; simp [level,pairMass,replace] at *; omega
  · have eq : k=1 := Fin.ext (by have : k.val≠0 := fun eq => h (Fin.ext eq); omega)
    subst k; simp [level,pairMass,replace] at *; omega

theorem floor (P : Patterns) : 6≤level P := by
  have a := positive (P 0); have b := positive (P 1); unfold level pairMass; omega

noncomputable def miss (P : Patterns) (t : Point 2) (j : Branch t) : Option (Branch (Source P t)) := by
  classical exact if h : ∃ i : Branch (Source P t), ¬Below (pointAt (Source P t) i) (pointAt t j)
    then some h.choose else none

theorem genuineIsUniversal {P : Patterns} {t : Point 2} {j : Branch t}
    (ok : miss P t j=none) : CompilerCore.Universal (Source P t) t j := by
  classical
  unfold miss at ok
  split at ok
  · contradiction
  · rename_i no; intro i; apply Classical.byContradiction; intro ni; exact no ⟨i,ni⟩

theorem missing {P : Patterns} {t : Point 2} {j : Branch t} {i : Branch (Source P t)}
    (ok : miss P t j=some i) : ¬Below (pointAt (Source P t) i) (pointAt t j) := by
  classical
  unfold miss at ok; split at ok
  · rename_i yes; have eq := Option.some.inj ok; exact eq ▸ yes.choose_spec
  · contradiction

theorem downward {P : Patterns} {t : Point 2} (avoids : Avoid P t) (j : Branch t) :
    Avoid P (pointAt t j) := by
  intro k e
  exact avoids k ((nativeMatchOrDive _ _).mpr (Or.inr ⟨j,e⟩))

def atChild (P : Patterns) (t : Point 2) (i : Option (Branch (Source P t))) : Patterns :=
  match i with
  | none => P
  | some i => replace P (colour t) i

theorem childAvoid {P : Patterns} {t : Point 2} (avoid : Avoid P t) (j : Branch t) :
    Avoid (atChild P t (miss P t j)) (pointAt t j) := by
  cases eq : miss P t j with
  | none => exact downward avoid j
  | some i =>
    intro k
    by_cases col : k=colour t
    · subst k; simpa [atChild,replace] using missing eq
    · simpa [atChild,replace,col] using downward avoid j k

noncomputable def regular (P : Patterns) (t : Point 2) :=
  (branches t).filter (fun j => (miss P t j).isNone)
noncomputable def classified (P : Patterns) (t : Point 2) :=
  (branches t).filter (fun j => (miss P t j).isSome)

theorem inRegular (P : Patterns) (t : Point 2) (j : Branch t) :
    j∈regular P t ↔ miss P t j=none := by simp [regular,inBranches]
theorem inClassified (P : Patterns) (t : Point 2) (j : Branch t) :
    j∈classified P t ↔ (miss P t j).isSome := by simp [classified,inBranches]

theorem regularLimit {P : Patterns} {t : Point 2} (p : Pure P) (avoid : Avoid P t) :
    (regular P t).length<(branches (Source P t)).length := by
  apply Nat.lt_of_not_ge; intro ge
  let s := Source P t
  let l := regular P t
  let pos (i : Branch s) : Fin l.length := ⟨(index s i).val,Nat.lt_of_lt_of_le (index s i).isLt ge⟩
  let g (i : Branch s) := l.get (pos i)
  have inj : ∀ i j, g i=g j → i=j := by
    intro i j h
    have eq := getInj (List.Pairwise.filter _ (branchesNodup t)) h
    have e : index s i=index s j := Fin.ext (congrArg (fun z : Fin l.length => z.val) eq)
    exact (getIndex s i).symm.trans ((congrArg (branches s).get e).trans (getIndex s j))
  have col : s.tree.colour s.root=t.tree.colour t.root := p (colour t) _ (refl _)
  apply CompilerCore.noUniversalAssignment (avoid (colour t)) col g _ inj
  intro i
  exact genuineIsUniversal ((inRegular _ _ _).mp (l.get_mem (pos i)))

theorem slotLimit {P : Patterns} {t : Point 2} (pureP : Pure P) (ok : Fits J P) (avoid : Avoid P t) :
    (regular P t).length<J := by
  have h := regularLimit pureP avoid
  have n := atMost (Source P t); have v := ok (colour t)
  change mass (Source P t)≤J at v; omega

/-- Different occurrences of even identical child patterns receive different
indices. This deterministic refinement keeps the tag count within 2+2J. -/
def typeID (J : Nat) (k : Fin 2) (i : Nat) := 2+k.val*J+i
theorem idRange {i J : Nat} (k : Fin 2) (h : i<J) : typeID J k i<2+2*J := by
  have b := k.isLt
  by_cases e : k.val=0
  · simp [typeID,e]; omega
  · have one : k.val=1 := by omega
    simp [typeID,one]; omega

#print axioms regularLimit
end PairClassify
