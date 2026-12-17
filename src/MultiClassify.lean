import NativeChildren
import CompilerCore

/-! q-colour version of `PairClassify` (Claude, independent track).
Only the pattern of the current vertex's colour is refined; the marker level is
`3 * (total pattern mass) + 6`, so no hypothesis on the number of colours is needed. -/
namespace MultiClassify
open StandardTree NativeChildren

abbrev Patterns (q : Nat) := Fin q → Point q

def total (f : Fin q → Nat) : Nat := ((List.finRange q).map f).sum

theorem single (f : Fin q → Nat) (k : Fin q) : f k≤total f :=
  memberBound (List.mem_map.mpr ⟨k,memAll k,rfl⟩)

private theorem listBound {α : Type} (xs : List α) (f : α → Nat) (J : Nat) (h : ∀ x∈xs, f x≤J) :
    (xs.map f).sum≤xs.length*J := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

theorem totalBound (f : Fin q → Nat) (J : Nat) (h : ∀ k, f k≤J) : total f≤q*J := by
  have := listBound (List.finRange q) f J (fun x _ => h x)
  simpa [total,List.length_finRange] using this

private theorem listUpdate {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup) (k : α)
    (f g : α → Nat) (same : ∀ l, l≠k → g l=f l) :
    (xs.map g).sum+(if k∈xs then f k else 0)=(xs.map f).sum+(if k∈xs then g k else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have nd' := (List.nodup_cons.mp nd)
    have ih' := ih nd'.2
    by_cases hx : x=k
    · subst hx
      have notIn : x∉xs := nd'.1
      simp only [notIn,if_false] at ih'
      simp only [List.map_cons,List.sum_cons,List.mem_cons,true_or,if_true]; omega
    · have gx := same x hx
      by_cases hk : k∈xs
      · have m : k∈x::xs := List.mem_cons_of_mem _ hk
        simp only [hk,if_true] at ih'
        simp only [List.map_cons,List.sum_cons,m,if_true,gx]; omega
      · have m : k∉x::xs := by simp [List.mem_cons]; exact ⟨fun e => hx e.symm,hk⟩
        simp only [hk,if_false] at ih'
        simp only [List.map_cons,List.sum_cons,m,if_false,gx]; omega

theorem totalUpdate (f g : Fin q → Nat) (k : Fin q) (same : ∀ l, l≠k → g l=f l) :
    total g+f k=total f+g k := by
  have := listUpdate (List.finRange q) (finNodup q) k f g same
  have hk : k∈List.finRange q := memAll k
  simp only [hk,if_true] at this
  exact this

def colour (p : Point q) := p.tree.colour p.root
noncomputable def pairMass (P : Patterns q) := total (fun k => mass (P k))
noncomputable def level (P : Patterns q) := 3*pairMass P+6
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
  have lt := smaller _ i
  have upd := totalUpdate (fun l => mass (P l)) (fun l => mass (replace P k i l)) k (by
    intro l ne; simp [replace,ne])
  have atK : mass (replace P k i k)=mass (pointAt (P k) i) := by simp [replace]
  simp only [atK] at upd
  unfold level pairMass; omega

theorem floor (P : Patterns q) : 6≤level P := by unfold level; omega

theorem levelBound {P : Patterns q} (fit : Fits J P) : level P≤3*(q*J)+6 := by
  have := totalBound (fun k => mass (P k)) J fit
  unfold level pairMass; omega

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

/-- Tag of a classified branch: (colour, index of the missed child pattern).
Headers use the values `0..q-1`, classified branches `q..q+q*J-1`. -/
def typeID (q J : Nat) (k : Fin q) (i : Nat) := q+k.val*J+i
theorem idRange {i J : Nat} (k : Fin q) (h : i<J) : typeID q J k i<q+q*J := by
  have b : k.val+1≤q := k.isLt
  have m := Nat.mul_le_mul_right J b
  rw [Nat.succ_mul] at m
  unfold typeID; omega

#print axioms regularLimit
#print axioms replaceDrop
end MultiClassify
