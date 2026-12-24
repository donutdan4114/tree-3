import TreeThree.RayCode
import TreeThree.TrioMoreNatural

/-! Guarded rows in the unlabelled pair game. The guard is the first
tree in an optimal one-colour game. Its remaining trees label successive
rows, each of which can run a full one-colour game. -/
noncomputable section
namespace TreeThree.GuardPair
open TreeResearch GlobalExchange
open ProfileTrees (E)
open QuadPhase (Trio Match cost Play)
open TrioMore (Pair pair)
open GoucherRuns (weak weakGrow)
open MarkerGrowth (iterate)
open RayShape (node project child tip up upIn upSize tipSize)

variable {A T S U V : Tree 1} {x y t : Nat}

def fork (A U : Tree 1) := node ![A,U]

theorem forkSize (A U) : (fork A U).n = 1+A.n+U.n := by
  simp [fork,RayShape.total,Fin.sum_univ_succ,Nat.add_assoc]

theorem left (A U) : E A (fork A U) := child ![A,U] 0
theorem right (A U) : E U (fork A U) := child ![A,U] 1

/-- Cancellation also holds if the source root maps below the target root. -/
theorem cancel (e : E (fork A U) (fork A V)) : E U V := by
  have cases (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide
  rcases project e with ⟨f,inj,h⟩ | ⟨j,h⟩
  · have var := h 1
    rcases cases (f 1) with eq|eq
    · rw [eq] at var
      have guard := h 0
      have g : f 0 = 1 := (cases _).resolve_left (fun z =>
        (by decide : (0:Fin 2) ≠ 1) (inj (z.trans eq.symm)))
      rw [g] at guard
      exact ProfileTrees.law.trans (show E U A from var) guard
    rw [eq] at var
    exact var
  · rcases cases j with rfl|rfl
    · have bad : (fork A U).n ≤ A.n := ProfileTrees.mono h
      rw [forkSize] at bad
      omega
    exact ProfileTrees.law.trans (right _ _) h

theorem down (e : E (up U) (up V)) : E U V := by
  rcases project e with ⟨_,_,h⟩|⟨_,h⟩
  · exact h 0
  exact ProfileTrees.law.trans (upIn U) h

def pad (T : Tree 1) := up (up T)

theorem padSize (T) : (pad T).n = T.n+2 := by simp [pad]; omega

theorem big (T) : 3 ≤ (pad T).n := by
  have := T.nonempty
  rw [padSize]
  omega

theorem forkBig (A U) : 3 ≤ (fork A U).n := by
  have := A.nonempty
  have := U.nonempty
  rw [forkSize]
  omega

/-- A fork can pass through an added unary stem only by diving. -/
theorem dive (e : E (fork A U) (up V)) : E (fork A U) V := by
  rcases project e with ⟨f,h,_⟩|⟨_,h⟩
  · have bad : 2 ≤ 1 := NativeChildren.finiteInjection f (fun _ _ => @h _ _)
    omega
  exact h

def Safe (A S : Tree 1) := S = A ∨ ¬ E A S

theorem reject (avoid : Safe A S) : ¬ E (fork A U) (pad S) := by
  intro e
  have h := dive (dive e)
  rcases avoid with rfl|bad
  · have m := ProfileTrees.mono h
    rw [forkSize] at m
    omega
  exact bad (ProfileTrees.law.trans (left _ _) h)

def move (A T U : Tree 1) : Trio := ![tip,pad T,fork A U]

theorem size (A T U) : cost (move A T U) = A.n + T.n + U.n + 4 := by
  change tip.n + (pad T).n + (fork A U).n = _
  rw [tipSize,padSize,forkSize]
  omega

theorem permit (A T U) : Pair (move A T U) := by
  refine ⟨0,tipSize,?_⟩
  intro i ne
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
  · contradiction
  · exact big T
  exact forkBig A U

/-- A variable arm cannot enter a tag while the guard is excluded. -/
theorem reflect (avoid : Safe A S) (e : Match (move A T U) (move A S V)) :
    E T S ∧ E U V := by
  obtain ⟨f,inj,h⟩ := e
  have cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  have no (X : Tree 1) (b : 3 ≤ X.n) (a : E X tip) : False := by
    have l := ProfileTrees.mono a
    rw [tipSize] at l
    omega
  have v := h 2
  have fixed : f 2 = 2 := by
    rcases cases (f 2) with z|z|z
    · rw [z] at v
      exact False.elim (no _ (forkBig _ _) v)
    · rw [z] at v
      exact False.elim (reject avoid v)
    exact z
  rw [fixed] at v
  have tag := h 1
  have eq : f 1 = 1 := by
    rcases cases (f 1) with z|z|z
    · rw [z] at tag
      exact False.elim (no _ (big _) tag)
    · exact z
    exact False.elim ((by decide : (1:Fin 3) ≠ 2) (inj (z.trans fixed.symm)))
  rw [eq] at tag
  exact ⟨down (down tag),cancel v⟩

theorem pack {us : List (Tree 1)} {s : Nat} (avoid : Safe A T)
    (ok : TreeLegal s us) (fit : A.n + T.n + s + 4 ≤ t) :
    Play t (us.map (move A T)) := by
  induction us generalizing s t with
  | nil => trivial
  | cons U us ih =>
    refine ⟨?_,?_,ih ok.2.2 (by omega)⟩
    · rw [size]
      have := ok.1
      omega
    intro Y m e
    obtain ⟨V,v,rfl⟩ := List.mem_map.mp m
    exact ok.2.1 V v (reflect avoid e).2

theorem row (avoid : Safe A T) (fit : A.n + T.n + y + 5 ≤ t) :
    ∃ xs, Play t xs ∧ xs.length = weak y ∧ ∀ X ∈ xs, ∃ U, X = move A T U := by
  obtain ⟨us,ok,_,len⟩ := (peakSpec (y+1) (fun _ : Tree 1 => True)).1
  refine ⟨us.map (move A T),pack avoid ok (by omega),by rw [List.length_map,len]; rfl,?_⟩
  intro X m
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp m
  exact ⟨U,rfl⟩

/-- A nonempty legal tag list yields one weak iteration per tag. -/
theorem blocks {tags : List (Tree 1)} {s : Nat} (ok : TreeLegal s tags)
    (avoid : ∀ T ∈ tags, Safe A T) (nonempty : 0 < tags.length)
    (hy : 1 ≤ y) (fit : A.n + s + y + 5 ≤ t) :
    ∃ xs, Play t xs ∧ iterate weak tags.length y ≤ xs.length ∧
      ∀ X ∈ xs, ∃ T ∈ tags, ∃ U, X = move A T U := by
  induction tags generalizing s t y with
  | nil => contradiction
  | cons T tags ih =>
    have bound := ok.1
    obtain ⟨xs,leg,len,seen⟩ := row (t:=t) (y:=y)
      (avoid T List.mem_cons_self) (by omega)
    rw [List.length_cons,iterate]
    have small : ∀ S ∈ tags, Safe A S := fun S m => avoid S (List.mem_cons_of_mem _ m)
    by_cases pos : 0 < tags.length
    · obtain ⟨ys,after,low,use⟩ := ih ok.2.2 small pos
        (t:=t+xs.length) (y:=weak y) (by have := weakGrow y; omega) (by omega)
      refine ⟨xs++ys,DecimalExchange.join leg after ?_,by rw [List.length_append]; omega,?_⟩
      · intro X m Y n e
        obtain ⟨U,rfl⟩ := seen _ m
        obtain ⟨S,h,V,rfl⟩ := use _ n
        exact ok.2.1 S h (reflect (small _ h) e).1
      intro X m
      rcases List.mem_append.mp m with u|v
      · exact ⟨T,List.mem_cons_self,seen _ u⟩
      obtain ⟨S,h,w⟩ := use _ v
      exact ⟨S,List.mem_cons_of_mem _ h,w⟩
    · have zero : tags.length = 0 := by omega
      rw [zero,iterate]
      exact ⟨xs,leg,len.ge,fun X m => ⟨T,List.mem_cons_self,seen X m⟩⟩

/-- The first tree can also serve as the first tag. Its own fork is
strictly too large to enter it, saving one entire row. -/
theorem allRows {x y t : Nat} (hy : 1 ≤ y) (fit : 2*x+y+7 ≤ t) :
    iterate weak (weak x) y ≤ pair t := by
  obtain ⟨tags,ok,_,len⟩ := (peakSpec (x+1) (fun _ : Tree 1 => True)).1
  change tags.length = weak x at len
  have big := weakGrow x
  cases tags with
  | nil => rw [List.length_nil] at len; omega
  | cons A tags =>
    have bound := ok.1
    have avoid : ∀ T ∈ A::tags, Safe A T := by
      intro T m
      rcases List.mem_cons.mp m with rfl|u
      · exact Or.inl rfl
      exact Or.inr (ok.2.1 _ u)
    obtain ⟨xs,leg,low,seen⟩ := blocks (A:=A) (t:=t)
      ok avoid (by rw [len]; omega) hy (by omega)
    rw [←len]
    apply low.trans
    apply (TrioMore.pairSpec t).2 xs leg
    intro X m
    obtain ⟨T,_,U,rfl⟩ := seen X m
    exact permit _ T U

theorem rowsFrom {x y t : Nat} (hx : 1 ≤ x) (hy : 1 ≤ y) (fit : 2*x+y+10 ≤ t) :
    iterate weak (weak x - 1) y ≤ pair t := by
  obtain ⟨tags,ok,_,len⟩ := (peakSpec (x+1) (fun _ : Tree 1 => True)).1
  change tags.length = weak x at len
  have big := weakGrow x
  cases tags with
  | nil => rw [List.length_nil] at len; omega
  | cons A tags =>
    rw [List.length_cons] at len
    have bound := ok.1
    obtain ⟨xs,leg,low,seen⟩ := blocks (A:=A) (t:=t)
      ok.2.2 (fun _ h => Or.inr (ok.2.1 _ h)) (by omega) hy (by omega)
    rw [show weak x - 1 = tags.length by omega]
    apply low.trans
    apply (TrioMore.pairSpec t).2 xs leg
    intro X m
    obtain ⟨T,_,U,rfl⟩ := seen X m
    exact permit A T U

theorem rows {x t : Nat} (h : 10 ≤ x) (fit : 3*x+10 ≤ t) :
    iterate weak (weak x - 1) x ≤ pair t :=
  rowsFrom (by omega) (by omega) (by omega)

#print axioms reflect
#print axioms blocks
#print axioms allRows
#print axioms rowsFrom
#print axioms rows
end TreeThree.GuardPair
end
