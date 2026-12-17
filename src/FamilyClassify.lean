import NativeChildren
import CompilerCore

namespace FamilyClassify

variable {q J : Nat}

open StandardTree NativeChildren
abbrev Patterns (q : Nat) := Fin q → Point q

def colour (p : Point q) := p.tree.colour p.root
noncomputable def pairMass (P : Patterns q) := ((List.finRange q).map (fun i => mass (P i))).sum
noncomputable def level (P : Patterns q) := 6+3*pairMass P
def Pure (P : Patterns q) := ∀ k x, Anc (P k).tree (P k).root x → (P k).tree.colour x=k
def Fits (J : Nat) (P : Patterns q) := ∀ k, mass (P k)≤J
def Avoid (P : Patterns q) (t : Point q) := ∀ k, ¬Below (P k) t
abbrev Source (P : Patterns q) (t : Point q) := P (colour t)

def replace (P : Patterns q) (k : Fin q) (i : Branch (P k)) (l : Fin q) : Point q :=
  if l=k then pointAt (P k) i else P l

theorem replacePure {P : Patterns q} (pureP : Pure P) (k : Fin q) (i : Branch (P k)) :
    Pure (replace P k i) := by
  intro l
  by_cases eq : l=k
  · subst l; rw [show replace P k i k=pointAt (P k) i by simp [replace]]
    intro x hx; exact pureP k x (trans i.property.1 hx)
  · rw [show replace P k i l=P l by simp [replace,eq]]; exact pureP l

theorem replaceFits {P : Patterns q} (size : Fits J P) (k : Fin q) (i : Branch (P k)) :
    Fits J (replace P k i) := by
  intro l
  by_cases eq : l=k
  · subst l; simpa [replace] using Nat.le_trans (Nat.le_of_lt (smaller _ i)) (size k)
  · simpa [replace,eq] using size l

theorem replaceDrop (P : Patterns q) (k : Fin q) (i : Branch (P k)) :
    level (replace P k i)+3≤level P := by
  let f (j : Fin q) := mass ((replace P k i) j)
  let g (j : Fin q) := mass (P j)
  have le (a : Fin q) : f a≤g a := by
    by_cases h : a=k
    · subst a; simpa [f,g,replace] using Nat.le_of_lt (smaller _ i)
    · simp [f,g,replace,h]
  have lt : f k<g k := by simpa [f,g,replace] using smaller _ i
  have sum (xs : List (Fin q)) : (xs.map f).sum≤(xs.map g).sum ∧
      (k∈xs → (xs.map f).sum<(xs.map g).sum) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have comp := le a
      simp only [List.map_cons,List.sum_cons]
      refine ⟨by omega,?_⟩
      intro mem; rcases List.mem_cons.mp mem with eq|tail
      · subst a; omega
      · have := ih.2 tail; omega
  have drop := (sum (List.finRange q)).2 (memAll k)
  change pairMass (replace P k i)<pairMass P at drop
  unfold level; omega

theorem floor (P : Patterns q) : 6≤level P := by unfold level; omega

theorem totalBound (P : Patterns q) (fit : Fits J P) : pairMass P≤q*J := by
  have cap (xs : List (Fin q)) : (xs.map (fun i => mass (P i))).sum≤xs.length*J := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have := fit a; simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega
  simpa [pairMass] using cap (List.finRange q)

noncomputable def miss (P : Patterns q) (t : Point q) (j : Branch t) : Option (Branch (Source P t)) := by
  classical exact if h : ∃ i : Branch (Source P t), ¬Below (pointAt (Source P t) i) (pointAt t j)
    then some h.choose else none

theorem genuineIsUniversal {P : Patterns q} {t : Point q} {j : Branch t}
    (ok : miss P t j=none) : CompilerCore.Universal (Source P t) t j := by
  classical
  unfold miss at ok
  split at ok
  · contradiction
  · rename_i no; intro i; apply Classical.byContradiction; intro ni; exact no ⟨i,ni⟩

theorem missing {P : Patterns q} {t : Point q} {j : Branch t} {i : Branch (Source P t)}
    (ok : miss P t j=some i) : ¬Below (pointAt (Source P t) i) (pointAt t j) := by
  classical
  unfold miss at ok; split at ok
  · rename_i yes; have eq := Option.some.inj ok; exact eq ▸ yes.choose_spec
  · contradiction

theorem downward {P : Patterns q} {t : Point q} (avoids : Avoid P t) (j : Branch t) :
    Avoid P (pointAt t j) := by
  intro k e
  exact avoids k ((nativeMatchOrDive _ _).mpr (Or.inr ⟨j,e⟩))

def atChild (P : Patterns q) (t : Point q) (i : Option (Branch (Source P t))) : Patterns q :=
  match i with
  | none => P
  | some i => replace P (colour t) i

theorem childAvoid {P : Patterns q} {t : Point q} (avoid : Avoid P t) (j : Branch t) :
    Avoid (atChild P t (miss P t j)) (pointAt t j) := by
  cases eq : miss P t j with
  | none => exact downward avoid j
  | some i =>
    intro k
    by_cases col : k=colour t
    · subst k; simpa [atChild,replace] using missing eq
    · simpa [atChild,replace,col] using downward avoid j k

noncomputable def regular (P : Patterns q) (t : Point q) :=
  (branches t).filter (fun j => (miss P t j).isNone)
noncomputable def classified (P : Patterns q) (t : Point q) :=
  (branches t).filter (fun j => (miss P t j).isSome)

theorem inRegular (P : Patterns q) (t : Point q) (j : Branch t) :
    j∈regular P t ↔ miss P t j=none := by simp [regular,inBranches]
theorem inClassified (P : Patterns q) (t : Point q) (j : Branch t) :
    j∈classified P t ↔ (miss P t j).isSome := by simp [classified,inBranches]

theorem regularLimit {P : Patterns q} {t : Point q} (p : Pure P) (avoid : Avoid P t) :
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

theorem slotLimit {P : Patterns q} {t : Point q} (pureP : Pure P) (ok : Fits J P) (avoid : Avoid P t) :
    (regular P t).length<J := by
  have h := regularLimit pureP avoid
  have n := atMost (Source P t); have v := ok (colour t)
  change mass (Source P t)≤J at v; omega

/-- Different occurrences of even identical child patterns receive different
indices. The first q identifiers are reserved for root colours. -/
def typeID (J : Nat) (k : Fin q) (i : Nat) := q+k.val*J+i
theorem idRange {i J : Nat} (k : Fin q) (h : i<J) : typeID J k i<q+q*J := by
  have step := Nat.mul_le_mul_right J (show k.val+1≤q from k.isLt)
  rw [Nat.succ_mul] at step; unfold typeID; omega

#print axioms regularLimit
end FamilyClassify
