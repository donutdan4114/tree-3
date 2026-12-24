import TreeThree.StarOpening

/-! Delay every move below a triple with two copies of the smaller
star. The third arm of the target need not be a star. This strengthens
the opening exchange to cover an entire initial segment. -/
noncomputable section
namespace TreeThree.StarDelay
open TreeResearch GlobalExchange
open ProfileTrees (E)
open RayShape (bush bushSize)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open TrioNext (Opt)
open StarWarm (leaves)
open StarSpare (High Two)
variable {A B : Tree 1} {x y : Trio} {pre xs ws : List Trio} {t p q : Nat}

/-- Drop the entire prefix through a suspected early blocker and replay
the remaining suffix, paying for the particular target marker B. -/
theorem exclude (ha : 3 ≤ A.n) (opt : Opt t Three (pre++x::xs))
    (warm : Play t ws) (allowed : ∀ y ∈ ws, Three y)
    (long : pre.length+2*A.n+B.n+2 ≤ ws.length)
    (test : ∀ y ∈ ws, High A y ∧ Two A y) : ¬ Match x ![A,A,B] := by
  intro e
  have s := opt.suffix
  have avoid : ∀ y ∈ xs, ¬ Match ![A,A,B] y :=
    fun y m f => s.1.2.1 y m (TrioNext.law.trans e f)
  obtain ⟨ys,ok,len,all⟩ := StarSpare.replayWith (t:=t+ws.length)
    s.1.2.2 avoid (by omega)
  have join : Play t (ws++ys) := by
    apply DecimalExchange.join warm ok
    intro y m u l
    obtain ⟨z,_,h⟩ := all u l
    exact h.avoid (test y m).1 (test y m).2
  have permit : ∀ u ∈ ys, Three u := by
    intro u l
    obtain ⟨z,m,h⟩ := all u l
    exact h.allowed ha (s.2.1 _ (List.mem_cons_of_mem _ m)).1
  have cap := opt.2.2 _ join (List.forall_mem_append.mpr ⟨allowed,permit⟩)
  rw [List.length_append,List.length_append,List.length_cons,len] at cap
  omega

def cut (t : Nat) := 2^(999*t)

theorem room (ht : 4 ≤ t) (len : 2^(1000*t) ≤ q) :
    t < cut t ∧ 2*cut t+3*t+2 ≤ q := by
  have l := Nat.lt_two_pow_self (n:=999*t)
  have h := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 999*t+2 ≤ 1000*t by omega)
  rw [Nat.pow_add] at h
  unfold cut
  omega

theorem early (opt : Opt Trio.initial Three (pre++x::xs))
    (k : pre.length < cut Trio.initial) (h : B.n ≤ Trio.initial+cut Trio.initial) :
    ¬ Match x ![bush leaves,bush leaves,B] := by
  obtain ⟨ws,ok,all,len,good⟩ := StarWarm.actual
  have r := room (by decide : 4 ≤ Trio.initial) len
  have sz : (bush leaves).n ≤ Trio.initial := by rw [bushSize]; decide
  exact exclude (by rw [bushSize]; decide) opt ok all (by omega)
    fun _ m => ⟨(good _ m).1,(good _ m).2.1⟩

/-- Every eligible shape below the target and affordable at the cut is
compulsory. This includes the target itself if it fits. -/
theorem forced (opt : Opt Trio.initial Three xs) (ok : Three x)
    (target : Match x ![bush leaves,bush leaves,B])
    (b : B.n ≤ Trio.initial+cut Trio.initial)
    (fit : cost x ≤ Trio.initial+cut Trio.initial) :
    Profile.Present Match xs x := by
  let k := cut Trio.initial
  have live : TrioNext.Live Three (xs.take k) x := by
    refine ⟨ok,?_⟩
    intro y m h
    obtain ⟨ls,rs,e⟩ := List.append_of_mem m
    have eq : xs = ls ++ y::(rs ++ xs.drop k) := by
      conv => lhs; rw [←List.take_append_drop k xs,e,List.append_assoc]
      rfl
    have a := congrArg List.length e
    rw [List.length_take,List.length_append,List.length_cons] at a
    exact early (pre:=ls) (xs:=rs ++ xs.drop k) (eq ▸ opt)
      (show ls.length < k by omega) b (TrioNext.law.trans h target)
  obtain ⟨ws,warm,all,len,_⟩ := StarWarm.actual
  have r := room (by decide : 4 ≤ Trio.initial) (len.trans (opt.2.2 ws warm all))
  have affordable : cost x ≤ Trio.initial+(xs.take k).length := by
    rw [List.length_take]
    unfold k
    omega
  have e : Opt Trio.initial Three (xs.take k ++ xs.drop k) := by
    rw [List.take_append_drop]
    exact opt
  obtain ⟨y,m,u,v⟩ := e.suffix.maxed.initial TrioNext.law live affordable
  exact ⟨y,List.mem_of_mem_drop m,u,v⟩

theorem onlyOne (a : High A x) (few : ¬ Two A x) :
    ∃ B, B.n ≤ cost x ∧ Match x ![A,A,B] := by
  have pick : ∃ i, ∀ j, j ≠ i → (x j).n ≤ A.n := by
    by_cases large : ∃ i, A.n < (x i).n
    · obtain ⟨i,h⟩ := large
      exact ⟨i,fun j ne => le_of_not_gt fun g => few ⟨j,i,ne,g,h⟩⟩
    push_neg at large
    exact ⟨0,fun j _ => large j⟩
  obtain ⟨i,h⟩ := pick
  have sz : (x i).n ≤ cost x := by
    unfold cost
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> omega
  let p := Equiv.swap i (2 : Fin 3)
  refine ⟨x i,sz,p,p.injective,?_⟩
  intro j
  by_cases eq : j = i
  · subst j
    rw [show p i = 2 by simp [p]]
    exact ProfileTrees.law.refl _
  have le := TrioNext.reverse (a j) (le_antisymm (ProfileTrees.mono (a j)) (h j eq))
  have ne : p j ≠ 2 := by simpa [p] using p.injective.ne eq
  rcases (by decide : ∀ k : Fin 3, k ≠ 2 → k=0 ∨ k=1) _ ne with e|e <;> rw [e] <;> exact le

/-- During the first t moves, two arms strictly exceed the smaller star. -/
theorem two (opt : Opt Trio.initial Three (pre++x::xs))
    (k : pre.length < Trio.initial) : Two (bush leaves) x := by
  by_contra few
  obtain ⟨B,b,h⟩ := onlyOne (A:=bush leaves) (StarHigh.high opt k) few
  have r := (room (by decide : 4 ≤ Trio.initial) le_rfl).1
  exact early opt (k.trans r) (b.trans (opt.suffix.1.1.trans
    (Nat.add_le_add_left (k.trans r).le _))) h

theorem second (opt : Opt Trio.initial Three (y::x::xs)) :
    ∃ i j, i ≠ j ∧ 281474976710656 ≤ (x i).n ∧ 281474976710656 ≤ (x j).n := by
  obtain ⟨i,j,ne,l,r⟩ := two (pre:=[y]) opt (by change 1 < Trio.initial; decide)
  rw [bushSize] at l r
  exact ⟨i,j,ne,l,r⟩

/-- In particular every choice of the third arm in this range occurs. -/
theorem target (opt : Opt Trio.initial Three xs) (ok : 3 ≤ B.n)
    (fit : 2*281474976710655+B.n ≤ Trio.initial+cut Trio.initial) :
    Profile.Present Match xs ![bush leaves,bush leaves,B] := by
  apply forced (B:=B) opt _ (TrioNext.law.refl _) (by omega)
  · change (bush leaves).n+(bush leaves).n+B.n ≤ _
    rw [bushSize]
    unfold leaves
    omega
  intro j
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) j with rfl|rfl|rfl
  · change 3 ≤ (bush leaves).n
    rw [bushSize]
    decide
  · change 3 ≤ (bush leaves).n
    rw [bushSize]
    decide
  exact ok

#print axioms target
#print axioms exclude
#print axioms room
#print axioms early
#print axioms forced
#print axioms onlyOne
#print axioms two
#print axioms second
end TreeThree.StarDelay
end
