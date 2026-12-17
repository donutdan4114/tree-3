import Std

/-! A recursive path order for upper bounds on controlled bad sequences.
A tree has an unrestricted slot and a list of finite slots of arities
0, 1, ... . We retain trailing empty slots. The list can grow when the
unrestricted argument strictly decreases. Every finite-slot change keeps
the length fixed and decreases the highest changed entry. -/
namespace TreeThree.Upper

inductive Code where
  | empty
  | unit
  | sum (a b : Code)
  | prod (a b : Code)
  | bag (a : Code)
  | tree (star : Code) (slots : List Code)
  deriving Repr

def Code.rank : Code → Nat
  | .empty => 0
  | .unit => 1
  | .sum .. => 2
  | .prod .. => 3
  | .bag .. => 4
  | .tree .. => 5

def Code.args : Code → List Code
  | .empty | .unit => []
  | .sum a b | .prod a b => [a,b]
  | .bag a => [a]
  | .tree a xs => a :: xs.reverse

theorem Code.arg_size {p x : Code} (h : x ∈ p.args) : sizeOf x < sizeOf p := by
  cases p with
  | empty | unit => simp [args] at h
  | sum a b | prod a b =>
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> simp <;> omega
  | bag a => simp [args] at h; subst x; simp
  | tree a xs =>
    simp only [args,List.mem_cons,List.mem_reverse] at h
    rcases h with rfl | h
    · simp; omega
    · have := List.sizeOf_lt_of_mem h
      simp; omega

/-- Strict path order. The smaller expression is the first argument. -/
inductive Lt : Code → Code → Prop where
  | child {p x} (mem : x ∈ Code.args p) : Lt x p
  | under {p x y} (mem : x ∈ Code.args p) (lt : Lt y x) : Lt y p
  | lower {p q : Code} (rank : q.rank < p.rank) (all : ∀ x ∈ q.args, Lt x p) : Lt q p
  | lex {p q : Code} {pre xs ys : List Code} {a b : Code}
      (rank : q.rank = p.rank) (small : q.args = pre ++ a::xs) (large : p.args = pre ++ b::ys)
      (len : pre ≠ [] → xs.length = ys.length) (lt : Lt a b)
      (all : ∀ x ∈ q.args, Lt x p) : Lt q p

private def Good (xs : List Code) := ∀ x ∈ xs, Acc Lt x

private theorem Good.head {x xs} (h : Good (x::xs)) : Acc Lt x := h x (by simp)
private theorem Good.tail {x xs} (h : Good (x::xs)) : Good xs :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)
private theorem Good.cons {x xs} (a : Acc Lt x) (b : Good xs) : Good (x::xs) := by
  intro y mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact a
  · exact b _ h

private inductive TailLt : List Code → List Code → Prop where
  | first {a b : Code} {xs ys : List Code} (smaller : Lt a b) (len : xs.length = ys.length) :
      TailLt (a::xs) (b::ys)
  | more {x : Code} {xs ys : List Code} (lt : TailLt xs ys) : TailLt (x::xs) (x::ys)

private inductive ArgsLt : List Code → List Code → Prop where
  | first {a b : Code} {xs ys : List Code} (smaller : Lt a b) : ArgsLt (a::xs) (b::ys)
  | more {x : Code} {xs ys : List Code} (lt : TailLt xs ys) : ArgsLt (x::xs) (x::ys)

private theorem argsLt {pre xs ys : List Code} {a b : Code}
    (len : pre ≠ [] → xs.length = ys.length) (lt : Lt a b) :
    ArgsLt (pre ++ a::xs) (pre ++ b::ys) := by
  cases pre with
  | nil => exact .first lt
  | cons z zs =>
    have l := len (by simp)
    apply ArgsLt.more
    clear len
    induction zs with
    | nil => exact .first lt l
    | cons _ _ ih => exact .more ih

/-- Induct lexicographically on a fixed number of accessible arguments. -/
private theorem tailsInd (n : Nat) (motive : List Code → Prop)
    (step : ∀ xs, xs.length = n → Good xs →
      (∀ ys, Good ys → TailLt ys xs → motive ys) → motive xs) :
    ∀ xs, xs.length = n → Good xs → motive xs := by
  induction n generalizing motive with
  | zero =>
    intro xs len good
    obtain rfl := List.length_eq_zero_iff.mp len
    exact step [] rfl good (fun _ _ lt => by cases lt)
  | succ n smaller =>
    intro xs len good
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have ax := good.head
      have rest := good.tail
      clear good
      have count := Nat.succ.inj len
      clear len
      induction ax generalizing xs with
      | intro x acc ih =>
        refine smaller (fun xs => motive (x::xs)) ?_ xs count rest
        intro us hu gu sub
        refine step (x::us) (by simp [hu]) (Good.cons (.intro _ acc) gu) ?_
        intro ys gy rel
        cases rel with
        | first lt eq => exact ih _ lt _ gy.tail (eq.trans hu)
        | more lt => exact sub _ gy.tail lt

/-- At the first argument the residual may introduce a fresh finite
arity bound. It needs only accessibility of the new tail entries. -/
private theorem argsInd (motive : List Code → Prop)
    (step : ∀ xs, Good xs → (∀ ys, Good ys → ArgsLt ys xs → motive ys) → motive xs) :
    ∀ xs, Good xs → motive xs := by
  intro xs good
  cases xs with
  | nil => exact step [] good (fun _ _ lt => by cases lt)
  | cons x xs =>
    have ax := good.head
    have rest := good.tail
    clear good
    induction ax generalizing xs with
    | intro x acc ih =>
      refine tailsInd xs.length (fun xs => motive (x::xs)) ?_ xs rfl rest
      intro us _ gu sub
      refine step (x::us) (Good.cons (.intro _ acc) gu) ?_
      intro ys gy rel
      cases rel with
      | first lt => exact ih _ lt _ gy.tail
      | more lt => exact sub _ gy.tail lt

/-- The inner induction obtains accessibility for every argument of
the smaller term before descending on the root and its vector. -/
private theorem close (p : Code) (ap : Good p.args)
    (lower : ∀ q : Code, q.rank < p.rank → Good q.args → Acc Lt q)
    (same : ∀ q : Code, q.rank = p.rank → Good q.args → ArgsLt q.args p.args → Acc Lt q) :
    Acc Lt p := by
  apply Acc.intro
  intro q
  induction e : sizeOf q using Nat.strongRecOn generalizing q with
  | ind n ih =>
    intro rel
    have ready (all : ∀ x ∈ q.args, Lt x p) : Good q.args := by
      intro x mem
      exact ih (sizeOf x) (by rw [←e]; exact Code.arg_size mem) x rfl (all x mem)
    cases rel with
    | child mem => exact ap _ mem
    | under mem lt => exact (ap _ mem).inv lt
    | lower rank all => exact lower _ rank (ready all)
    | lex rank small large len lt all =>
      apply same _ rank (ready all)
      rw [small,large]
      exact argsLt len lt

private theorem build (k : Nat) : ∀ p : Code, p.rank = k → Good p.args → Acc Lt p := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have core : ∀ xs, Good xs → ∀ p : Code, p.rank = k → p.args = xs → Acc Lt p := by
      apply argsInd
      intro xs good rec p rank args
      subst xs
      apply close p good
      · intro q lt
        exact ih q.rank (by rw [←rank]; exact lt) q rfl
      · intro q eq g lt
        exact rec q.args g lt q (eq.trans rank) rfl
    exact fun p h good => core p.args good p h rfl

theorem wf : WellFounded Lt := by
  constructor
  intro p
  induction e : sizeOf p using Nat.strongRecOn generalizing p with
  | ind n ih =>
    apply build p.rank p rfl
    intro x mem
    exact ih (sizeOf x) (by rw [←e]; exact Code.arg_size mem) x rfl

namespace Lt

theorem sumLeft {a b c : Code} (lt : Lt a b) : Lt (.sum a c) (.sum b c) := by
  refine Lt.lex (pre:=[]) (xs:=[c]) (ys:=[c]) rfl rfl rfl (by simp) lt ?_
  intro x mem
  simp [Code.args] at mem
  rcases mem with rfl | rfl
  · exact .under (by simp [Code.args]) lt
  · exact .child (by simp [Code.args])

theorem sumRight {a b c : Code} (lt : Lt a b) : Lt (.sum c a) (.sum c b) := by
  refine Lt.lex (pre:=[c]) (xs:=[]) (ys:=[]) rfl rfl rfl (by simp) lt ?_
  intro x mem
  simp [Code.args] at mem
  rcases mem with rfl | rfl
  · exact .child (by simp [Code.args])
  · exact .under (by simp [Code.args]) lt

theorem prodLeft {a b c : Code} (lt : Lt a b) : Lt (.prod a c) (.prod b c) := by
  refine Lt.lex (pre:=[]) (xs:=[c]) (ys:=[c]) rfl rfl rfl (by simp) lt ?_
  intro x mem
  simp [Code.args] at mem
  rcases mem with rfl | rfl
  · exact .under (by simp [Code.args]) lt
  · exact .child (by simp [Code.args])

theorem prodRight {a b c : Code} (lt : Lt a b) : Lt (.prod c a) (.prod c b) := by
  refine Lt.lex (pre:=[c]) (xs:=[]) (ys:=[]) rfl rfl rfl (by simp) lt ?_
  intro x mem
  simp [Code.args] at mem
  rcases mem with rfl | rfl
  · exact .child (by simp [Code.args])
  · exact .under (by simp [Code.args]) lt

theorem bag {a b : Code} (lt : Lt a b) : Lt (.bag a) (.bag b) := by
  refine Lt.lex (pre:=[]) (xs:=[]) (ys:=[]) rfl rfl rfl (by simp) lt ?_
  intro x mem
  simp [Code.args] at mem
  subst x
  exact .under (by simp [Code.args]) lt

theorem treeStar {a b : Code} {xs ys : List Code}
    (lt : Lt a b) (all : ∀ x ∈ xs, Lt x (.tree b ys)) :
    Lt (.tree a xs) (.tree b ys) := by
  refine Lt.lex (pre:=[]) (xs:=xs.reverse) (ys:=ys.reverse) rfl rfl rfl (by simp) lt ?_
  intro x mem
  simp [Code.args] at mem
  rcases mem with rfl | h
  · exact .under (by simp [Code.args]) lt
  · exact all x h

theorem treeSlot {a b star : Code} {xs ys high : List Code}
    (lt : Lt a b) (len : xs.length = ys.length)
    (all : ∀ x ∈ xs, Lt x (.tree star (ys ++ b::high))) :
    Lt (.tree star (xs ++ a::high)) (.tree star (ys ++ b::high)) := by
  refine Lt.lex (pre:=star :: high.reverse) (xs:=xs.reverse) (ys:=ys.reverse) rfl
    (by simp [Code.args]) (by simp [Code.args]) (by simp [len]) lt ?_
  intro x mem
  simp only [Code.args,List.mem_cons,List.mem_reverse,List.mem_append] at mem
  rcases mem with rfl | h | rfl | h
  · exact .child (by simp [Code.args])
  · exact all x h
  · exact .under (by simp [Code.args]) lt
  · exact .child (by simp [Code.args,h])

end Lt

#print axioms wf

end TreeThree.Upper

