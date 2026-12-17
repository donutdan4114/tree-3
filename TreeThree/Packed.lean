import TreeThree.DigitSlack
import TreeThree.Conflicts
import FriedmanOrderBridge

/-! Encode all pairwise tests by powers in a single product of sums.
Its factors are indexed by individual moves or by a single check.
The proof expands the product, but the expression does not. -/
namespace TreeThree.Packed
open DigitProduct DigitSlack Conflicts TurnChoices

abbrev Vector := List (List (Nat × Nat))
abbrev Pick (fs : List (List Move)) (xs : List Move) := List.Forall₂ (fun f x => x ∈ f) fs xs

def entry (b : Nat) (cs : List Check) (j : Nat) (x : Move) : Nat × Nat :=
  (score x, pack b (cs.map (fun c => c j x)))

def columns (b : Nat) (cs : List Check) : List (List Move) → Vector
  | [] => []
  | f::fs => f.map (entry b cs fs.length) :: columns b cs fs

def tallies (cs : List Check) (xs : List Move) := cs.map (fun c => total c xs)

private theorem colNil (b : Nat) (cs : List Check) : pack b (tallies cs []) = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [tallies,List.map_cons,pack,total] at *; rw [ih]; simp

private theorem colSum (b : Nat) (cs : List Check) (x : Move) (xs : List Move) :
    pack b (tallies cs (x::xs)) = (entry b cs xs.length x).2 + pack b (tallies cs xs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [tallies,List.map_cons,entry,pack,total] at *
    rw [ih,Nat.mul_add]
    omega

private theorem sizes {fs : List (List Move)} {xs} (h : Pick fs xs) : fs.length=xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

theorem columnSpec {b : Nat} {cs : List Check} {fs : List (List Move)} {s e} :
    Achieves (columns b cs fs) s e ↔
      ∃ xs, Pick fs xs ∧ s=(xs.map score).sum ∧ e=pack b (tallies cs xs) := by
  induction fs generalizing s e with
  | nil =>
    constructor
    · intro h
      rw [columns,Achieves] at h
      exact ⟨[],.nil,h.1,h.2.trans (colNil b cs).symm⟩
    · rintro ⟨xs,p,rfl,rfl⟩
      cases p
      exact ⟨rfl,colNil b cs⟩
  | cons f fs ih =>
    rw [columns,Achieves]
    constructor
    · rintro ⟨p,hp,a,v,h,rfl,rfl⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      obtain ⟨xs,ok,rfl,rfl⟩ := ih.mp h
      refine ⟨x::xs,.cons hx ok,rfl,?_⟩
      rw [colSum,sizes ok]
    · rintro ⟨xs,p,rfl,rfl⟩
      cases p with
      | cons hx h =>
        refine ⟨_,List.mem_map_of_mem hx,_,_,ih.mpr ⟨_,h,rfl,rfl⟩,rfl,?_⟩
        rw [colSum,sizes h]

def tests (n : Nat) := checks n (turns n)

def factors (n : Nat) : Vector :=
  columns (base n) (tests n) (turns n) ++ slack n (tests n).length

def aim (n : Nat) := target n (tests n).length

private theorem scoreCap {fs xs} (h : Pick fs xs) : (xs.map score).sum ≤ fs.length := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons f x fs xs _ _ ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have := small x
    omega

theorem cap (n : Nat) (s e : Nat) (h : Achieves (factors n) s e) : s ≤ n := by
  obtain ⟨a,b,c,d,one,two,rfl,_⟩ := DigitSlack.append.mp h
  obtain ⟨xs,ok,rfl,_⟩ := columnSpec.mp one
  rw [zero two,Nat.add_zero]
  exact Nat.le_trans (scoreCap ok) (slots n).le

private theorem fillable {n : Nat} {xs : List Move} (h : Pick (turns n) xs) :
    (∃ e, Achieves (slack n (tests n).length) 0 e ∧
      pack (base n) (tallies (tests n) xs) + e = aim n) ↔
    xs.Pairwise (fun x y => legal x y = true) := by
  have lo : (turns n).length ≤ n := (slots n).le
  have limit : ∀ d∈tallies (tests n) xs, d ≤ 2*n := by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    exact bounded lo h c hc
  have len : (tallies (tests n) xs).length=(tests n).length := List.length_map _
  have alg := DigitSlack.correct limit
  rw [len] at alg
  rw [aim,alg,←Conflicts.exact lo h]
  constructor
  · intro ok c hc
    exact ok _ (List.mem_map_of_mem hc)
  · intro ok d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    exact ok c hc

theorem feasible {n s : Nat} :
    Achieves (factors n) s (aim n) ↔ ∃ xs, Good (turns n) xs ∧ (xs.map score).sum = s := by
  rw [factors,DigitSlack.append]
  constructor
  · rintro ⟨a,b,c,d,one,two,rfl,eq⟩
    obtain ⟨xs,ok,rfl,rfl⟩ := columnSpec.mp one
    obtain rfl := zero two
    exact ⟨xs,⟨ok,(fillable ok).mp ⟨d,two,eq.symm⟩⟩,rfl⟩
  · rintro ⟨xs,⟨pick,all⟩,rfl⟩
    obtain ⟨e,ok,eq⟩ := (fillable pick).mpr all
    exact ⟨_,_,0,e,columnSpec.mpr ⟨_,pick,rfl,rfl⟩,ok,rfl,eq.symm⟩

def width (fs : Vector) := (fs.map List.length).sum + 1

private theorem space (fs : Vector) : (fs.map List.length).prod < 2^(width fs) := by
  have bound (xs : List Nat) : xs.prod ≤ 2^xs.sum := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      rw [List.prod_cons,List.sum_cons,Nat.pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self.le ih
  unfold width
  apply Nat.lt_of_le_of_lt (bound _)
  rw [Nat.pow_succ]
  have : 0 < 2^(fs.map List.length).sum := Nat.pow_pos (by decide)
  omega

def value (n : Nat) :=
  let fs := factors n
  let w := width fs
  let L := w*(n+1)
  Nat.log2 ((product fs w L / 2^(L*aim n)) % 2^L) / w

theorem formula (n : Nat) (h : StandardTree.TREE 3 ≤ n) :
    FriedmanOrderBridge.TREE 3 = value n := by
  rw [FriedmanOrderBridge.TREE_eq_native]
  apply extract (cap n) (space (factors n)) rfl (Nat.succ_pos _)
  · exact feasible.mpr (lower n h)
  · intro s a
    obtain ⟨xs,hx,rfl⟩ := feasible.mp a
    exact upper hx

#print axioms feasible
#print axioms formula
end TreeThree.Packed
