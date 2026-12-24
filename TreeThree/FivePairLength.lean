import TreeThree.SingleSideSplit

/-! The product length requires five successive evaluations of one
pair function. We do not yet know its value even at the first input. -/
noncomputable section
namespace TreeThree.FivePair
open TreeResearch GlobalExchange
open QuadPhase (Trio Play)
open StarWarm (leaves)
open MiddleCut (Pairs)
open MarkedCut (Product Later)
variable {k r s n m : Nat}

theorem existsLength (hk : 6 ≤ k) (r : Nat) :
    ∃ n, Trio.Maximum (Pairs k) (3*(k+3)+r) n := by
  classical
  let s := 3*(k+3)+r
  let P := fun n => ∃ xs, Play s xs ∧ (∀ x ∈ xs, Pairs k x) ∧ xs.length = n
  have p : P 0 := ⟨[],trivial,by simp,rfl⟩
  refine ⟨_,Nat.findGreatest_spec (Nat.zero_le (TrioMore.triple s)) p,?_⟩
  intro xs q h
  have bound := (TrioMore.tripleSpec s).2 xs q
    (fun x i => MiddleCut.productThree hk (h x i).1)
  exact Nat.le_findGreatest bound (show P xs.length from ⟨_,q,h,rfl⟩)

def pairs (r : Nat) := (existsLength (k:=leaves-1) (by decide) r).choose

theorem spec (eq : k = leaves-1) (r) :
    Trio.Maximum (Pairs k) (3*(k+3)+r) (pairs r) := by
  subst k
  exact (existsLength (k:=leaves-1) (by decide) r).choose_spec

def step (r : Nat) := r+1+pairs r
def stop := step^[5] 2

theorem total {a b c d e : Nat} (ha : pairs 2 = a) (hb : pairs (3+a) = b)
    (hc : pairs (4+a+b) = c) (hd : pairs (5+a+b+c) = d) (he : pairs (6+a+b+c+d) = e) :
    stop = 7+a+b+c+d+e := by
  have l : step 2 = 3+a := by unfold step; omega
  have f : step (3+a) = 4+a+b := by unfold step; omega
  have g : step (4+a+b) = 5+a+b+c := by unfold step; omega
  have h : step (5+a+b+c) = 6+a+b+c+d := by unfold step; omega
  have p : step (6+a+b+c+d) = 7+a+b+c+d+e := by unfold step; omega
  change step (step (step (step (step 2)))) = _
  rw [l,f,g,h,p]

theorem stages (eq : k = leaves-1) :
    ∃ n, Trio.Maximum (Later k) (Trio.initial+stop) n ∧
      7 ≤ stop ∧ TrioMore.triple Trio.initial = stop+n := by
  obtain ⟨q,c,d,e,n,m,u,v,w,f,g⟩ := SideSteps.length eq
  obtain ⟨a,b,rfl,l,r⟩ := SingleSide.length eq m
  rw [show 2+(2+a+b) = 4+a+b by omega] at u
  rw [show 3+(2+a+b)+c = 5+a+b+c by omega] at v
  rw [show 4+(2+a+b)+c+d = 6+a+b+c+d by omega] at w
  have h := total ((spec eq _).unique l) ((spec eq _).unique r)
    ((spec eq _).unique u) ((spec eq _).unique v) ((spec eq _).unique w)
  refine ⟨n,?_,by omega,by omega⟩
  rw [show Trio.initial+stop = Trio.initial+5+(2+a+b)+c+d+e by omega]
  exact f

#print axioms existsLength
#print axioms spec
#print axioms total
#print axioms stages
end TreeThree.FivePair
end
