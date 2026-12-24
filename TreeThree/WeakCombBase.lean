import TreeThree.WeakShortPath

/-! Below K(2,2) every fork has a leaf child. Record the lengths of
the successive unary runs until the fourth fork. -/
namespace TreeThree.WeakComb
open TreeResearch
open NativeBranches (Enters real constructorLaw graft)
open NativeComb (Mono leaf compose ident leafAt)
open CompilerMarkers (pair pairLaw pairKids marker sizePair embSize enterChild)
open MarkerRank (stem unary stemSize intoStem positive)
open BinaryBudget (BinaryCode)
open GreenStem (path branch code double Run)
open WeakTree
variable {X Y Z W A D : Mono} {a b c d e f i j k t : Nat} {xs : List Mono}

def K22 := branch 0 1 1
def fork (a : Nat) (X : Mono) := stem a (pair X leaf)
def one (a b : Nat) := fork a (path b)
def two (a b c : Nat) := fork a (one b c)
def three (a b c d : Nat) := fork a (two b c d)
def four := fork 0 (three 0 0 0 0)

theorem forkMono (ab : a ≤ b) (h : Enters X Y) : Enters (fork a X) (fork b Y) :=
  monoStem ab (monoPair h (ident _))

theorem oneMono (ac : a ≤ c) (bd : b ≤ d) : Enters (one a b) (one c d) :=
  forkMono ac (monoPath bd)

theorem twoMono (ad : a ≤ d) (be : b ≤ e) (cf : c ≤ f) : Enters (two a b c) (two d e f) :=
  forkMono ad (oneMono be cf)

theorem threeMono (ae : a ≤ e) (bf : b ≤ f) (ci : c ≤ i) (dj : d ≤ j) :
    Enters (three a b c d) (three e f i j) := forkMono ae (twoMono bf ci dj)

theorem forkSize (a X) : (fork a X).nodes.length = 2+a+X.nodes.length := by
  rw [fork,stemSize,sizePair,show leaf.nodes.length = 1 from rfl]
  omega

inductive Piece where
  | p (a : Nat)
  | o (a b : Nat)
  | t (a b c : Nat)
  | r (a b c d : Nat)

def tree : Piece → Mono
  | .p a => path a
  | .o a b => one a b
  | .t a b c => two a b c
  | .r a b c d => three a b c d

def fee : Piece → Nat
  | .p a => 1+a
  | .o a b => 3+a+b
  | .t a b c => 5+a+b+c
  | .r a b c d => 7+a+b+c+d

theorem treeSize (x) : (tree x).nodes.length = fee x := by
  cases x <;> simp only [tree,fee,one,two,three,forkSize,GreenStem.pathSize] <;> omega

def Hit (x y : Piece) := Enters (tree x) (tree y)
abbrev Play := Legal Hit fee

def Form (X : Mono) := (∃ x, Same (tree x) X) ∨ Enters four X

theorem trim (h : Normal X) : X = leaf ∨ Enters (path 1) X := by
  cases h with
  | tip => exact .inl rfl
  | one => exact .inr (monoU (leafAt _))
  | two => exact .inr (riseL (leafAt _) _)

theorem Form.up (h : Form X) : Form (unary X) := by
  rcases h with ⟨x,g⟩|e
  · left
    cases x with
    | p a => exact ⟨.p (a+1),g.up⟩
    | o a b => exact ⟨.o (a+1) b,g.up⟩
    | t a b c => exact ⟨.t (a+1) b c,g.up⟩
    | r a b c d => exact ⟨.r (a+1) b c d,g.up⟩
  exact .inr (WeakTree.up e)

theorem Form.pair (h : Form X) : Form (CompilerMarkers.pair X leaf) := by
  rcases h with ⟨x,g⟩|e
  · have p := g.paired (Same.refl leaf)
    cases x with
    | p a => exact .inl ⟨.o 0 a,p⟩
    | o a b => exact .inl ⟨.t 0 a b,p⟩
    | t a b c => exact .inl ⟨.r 0 a b c,p⟩
    | r a b c d =>
      exact .inr (monoPair (compose (threeMono (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _)) g.1) (ident _))
  exact .inr (inLeft e _)

theorem Form.move (h : Form X) (e : Same X Y) : Form Y := by
  rcases h with ⟨x,g⟩|d
  · exact .inl ⟨x,g.trans e⟩
  exact .inr (compose d e.1)

theorem form (h : Normal X) (ban : ¬ Enters K22 X) : Form X := by
  induction h with
  | tip => exact .inl ⟨.p 0,Same.refl _⟩
  | one _ ih => exact (ih (fun e => ban (up e))).up
  | two x y ih jh =>
    rcases trim y with rfl|d
    · exact (ih (fun e => ban (inLeft e _))).pair
    rcases trim x with rfl|c
    · exact (jh (fun e => ban (inRight _ e))).pair.move (swapped _ _)
    exact (ban (monoPair c d)).elim

theorem parse (bin : BinaryCode X) (ban : ¬ Enters K22 X) : Form X := by
  obtain ⟨A,h,e⟩ := normalize X bin
  exact (form h (fun k => ban (compose k e.1))).move e

theorem project (ok : Run t xs) (all : ∀ X ∈ xs, ∃ x, Same (tree x) X) :
    ∃ ys, Play t ys ∧ ys.length = xs.length ∧ ∀ y ∈ ys, ∃ X ∈ xs, Same (tree y) X := by
  induction xs generalizing t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons X xs ih =>
    obtain ⟨x,e⟩ := all X (.head _)
    obtain ⟨ys,leg,len,each⟩ := ih ok.2.2 (fun Y m => all Y (.tail _ m))
    refine ⟨x::ys,⟨?_,?_,leg⟩,by simp [len],?_⟩
    · rw [←treeSize,e.size]; exact ok.1
    · intro y m cmp
      obtain ⟨Y,k,g⟩ := each y m
      exact ok.2.1 _ k (compose e.2 (compose cmp g.1))
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨X,.head _,e⟩
    obtain ⟨Y,k,g⟩ := each y m
    exact ⟨Y,.tail _ k,g⟩

#print axioms parse
end TreeThree.WeakComb
