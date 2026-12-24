import TreeThree.BinaryDelay

/-! A repeated minimum cannot open Three when there is a long preliminary
play above it. The residual with a low arm uses two guarded forks. In the
other residual one tree holds the three original arms beside a marker. -/
noncomputable section
namespace TreeThree.StarSpare
open TreeResearch GlobalExchange
open ProfileTrees (E)
open QuadPhase (Trio Match cost Play)
open TrioMore (Three)
open TrioNext (Opt)
open RayShape (node child project)
open GuardPair (fork forkSize)
open ArmReplay (copy)

variable {A B R : Tree 1} {x y u v : Trio} {i j : Fin 3}
variable {t s : Nat} {ws xs : List Trio}

def pack (B : Tree 1) (x : Trio) := node (Fin.cons B x : Fin 4 → Tree 1)

theorem packSize (B x) : (pack B x).n = 1+B.n+cost x := by
  simp [pack,RayShape.total,Fin.sum_univ_succ,cost,Nat.add_assoc]

private theorem fixed (miss : ∀ i, ¬ E B (y i)) {j : Fin 4}
    (h : E B ((Fin.cons B y : Fin 4 → Tree 1) j)) : j = 0 := by
  cases j using Fin.cases with
  | zero => rfl
  | succ j => exact (miss j h).elim

theorem unpack (miss : ∀ i, ¬ E B (y i)) (e : E (pack B x) (pack B y)) : Match x y := by
  rcases project e with ⟨p,inj,sub⟩|⟨j,h⟩
  · have z := fixed miss (sub 0)
    have next (i : Fin 3) : ∃ j : Fin 3, p i.succ = j.succ := by
      have ne : p i.succ ≠ 0 := fun eq => i.succ_ne_zero (inj (eq.trans z.symm))
      generalize p i.succ = k at *
      cases k using Fin.cases with
      | zero => contradiction
      | succ k => exact ⟨k,rfl⟩
    choose f hf using next
    refine ⟨f,fun {i j} h => Fin.succ_inj.mp (inj
      ((hf i).trans ((congrArg Fin.succ h).trans (hf j).symm))),?_⟩
    intro i
    have g := sub i.succ
    rw [hf] at g
    exact g
  · have sub : E B (pack B x) := child (Fin.cons B x : Fin 4 → Tree 1) 0
    rw [fixed miss (ProfileTrees.law.trans sub h)] at h
    have bad : (pack B x).n ≤ B.n := ProfileTrees.mono h
    rw [packSize] at bad
    omega

def High (A : Tree 1) (x : Trio) := ∀ i, E A (x i)
def Two (A : Tree 1) (x : Trio) := ∃ i j, i ≠ j ∧ A.n < (x i).n ∧ A.n < (x j).n

theorem send (all : High A y) (has : E B (y i)) : Match ![A,A,B] y := by
  let p := Equiv.swap (2 : Fin 3) i
  refine ⟨p,p.injective,?_⟩
  intro k
  rcases (by decide : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2) k with rfl | rfl | rfl
  · exact all _
  · exact all _
  simpa [p] using has

theorem High.map (all : High A x) (e : Match x y) : High A y := by
  obtain ⟨p,inj,h⟩ := e
  intro j
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective inj j
  exact ProfileTrees.law.trans (all _) (h _)

theorem Two.map (big : Two A x) (e : Match x y) : Two A y := by
  obtain ⟨p,inj,h⟩ := e
  obtain ⟨i,j,ne,l,r⟩ := big
  exact ⟨_,_,inj.ne ne,l.trans_le (ProfileTrees.mono (h i)),r.trans_le (ProfileTrees.mono (h j))⟩

private theorem singleton (A R : Tree 1) : ¬ Two A ![A,A,R] := by
  have last (i : Fin 3) (h : A.n < (![A,A,R] i).n) : i = 2 := by
    rcases (by decide : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2) i with rfl | rfl | rfl
    · exact (Nat.lt_irrefl _ h).elim
    · exact (Nat.lt_irrefl _ h).elim
    rfl
  rintro ⟨i,j,ne,l,r⟩
  exact ne ((last _ l).trans (last _ r).symm)

private theorem packed (all : High A x) : High A ![A,A,pack B x] := by
  intro k
  rcases (by decide : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2) k with rfl | rfl | rfl
  · exact ProfileTrees.law.refl _
  · exact ProfileTrees.law.refl _
  exact ProfileTrees.law.trans (all 0) (child (Fin.cons B x : Fin 4 → Tree 1) 1)

private theorem unguarded (miss : ¬ E A (x i)) : ¬ High A (copy A id x i 0) := by
  intro h
  exact miss (by simpa [copy] using h i)

private theorem guarded (x : Trio) (i : Fin 3) : Two A (copy A id x i 0) := by
  obtain ⟨a,b,ab,ai,bi⟩ := (by decide : ∀ i : Fin 3, ∃ a b, a≠b ∧ a≠i ∧ b≠i) i
  refine ⟨a,b,ab,?_,?_⟩
  · simp only [copy,if_neg ai,ArmReplay.stem,forkSize]
    omega
  simp only [copy,if_neg bi,ArmReplay.stem,forkSize]
  omega

private theorem unpackMatch (all : High A x) (miss : ∀ i, ¬ E B (y i))
    (e : Match ![A,A,pack B x] ![A,A,pack B y]) : Match x y := by
  obtain ⟨p,_,h⟩ := e
  have lhs : A.n < (pack B x).n := by
    have := ProfileTrees.mono (all 0)
    rw [packSize,cost]
    omega
  have m := h 2
  rcases (by decide : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2) (p 2) with eq | eq | eq <;> rw [eq] at m
  · exact (not_le_of_gt lhs (ProfileTrees.mono m)).elim
  · exact (not_le_of_gt lhs (ProfileTrees.mono m)).elim
  exact unpack miss m

/-- In the low case the two other arms must receive guarded forks.
In the high case the three inputs all avoid the fixed marker. -/
inductive Image (A B : Tree 1) (x : Trio) : Trio → Prop
  | low (i : Fin 3) (miss : ¬ E A (x i)) : Image A B x (copy A id x i 0)
  | high (all : High A x) (miss : ∀ i, ¬ E B (x i)) : Image A B x ![A,A,pack B x]

theorem choose (avoid : ¬ Match ![A,A,B] x) : ∃ u, Image A B x u := by
  by_cases h : High A x
  · exact ⟨_,.high h (fun _ e => avoid (send h e))⟩
  unfold High at h
  push_neg at h
  obtain ⟨i,miss⟩ := h
  exact ⟨_,.low i miss⟩

theorem Image.reflect (a : Image A B x u) (b : Image A B y v) (h : Match u v) :
    Match x y := by
  cases a with
  | low i m =>
    cases b with
    | low j n =>
      exact ArmReplay.reflect (P:=fun T => ¬ E A T) m n n (fun _ _ _ _ g => g) h
    | high _ _ => exact (singleton _ _ ((guarded _ _).map h)).elim
  | high all _ =>
    cases b with
    | low j n => exact (unguarded n ((packed all).map h)).elim
    | high _ miss => exact unpackMatch all miss h

theorem Image.avoid (a : Image A B x u) (high : High A y) (large : Two A y) :
    ¬ Match y u := by
  intro h
  cases a with
  | low i m => exact unguarded m (high.map h)
  | high _ _ => exact singleton _ _ (large.map h)

theorem Image.price (a : Image A B x u) :
    cost u ≤ cost x + 2*A.n+B.n+1 := by
  cases a with
  | low i m =>
    have h := ArmReplay.price A id x i 0
    simp only [id] at h
    have := B.nonempty
    omega
  | high _ _ =>
    change A.n+A.n+(pack B x).n ≤ _
    rw [packSize]
    omega

theorem Image.costBound (a : Image A B x u) (small : B.n ≤ A.n+2) :
    cost u ≤ cost x + 3*A.n+3 := by
  have := a.price
  omega

theorem Image.allowed (a : Image A B x u) (ha : 3 ≤ A.n) (ok : Three x) :
    Three u := by
  cases a with
  | low i m => exact ArmReplay.allow (c:=id) (x:=x) (i:=i) (ok i)
  | high _ _ =>
    intro k
    rcases (by decide : ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2) k with rfl | rfl | rfl
    · exact ha
    · exact ha
    change 3 ≤ (pack B x).n
    rw [packSize,cost]
    have := ok 0
    omega

/-- Replay one move for each move of the original suffix. Only an
additive increase in the initial allowance is needed. -/
theorem replayWith (ok : Play s xs)
    (miss : ∀ x ∈ xs, ¬ Match ![A,A,B] x) (fit : s+2*A.n+B.n+1 ≤ t) :
    ∃ ys, Play t ys ∧ ys.length = xs.length ∧ ∀ u ∈ ys, ∃ x ∈ xs, Image A B x u := by
  induction xs generalizing s t with
  | nil => exact ⟨[],trivial,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨u,h⟩ := choose (miss x List.mem_cons_self)
    obtain ⟨ys,play,len,all⟩ := ih (t:=t+1) ok.2.2
      (fun z m => miss z (List.mem_cons_of_mem _ m)) (by omega)
    refine ⟨u::ys,⟨?_,?_,play⟩,by rw [List.length_cons,List.length_cons,len],?_⟩
    · have := h.price
      have := ok.1
      omega
    · intro v m e
      obtain ⟨y,l,k⟩ := all v m
      exact ok.2.1 y l (h.reflect k e)
    intro v m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨y,l,k⟩ := all v m
    exact ⟨y,List.mem_cons_of_mem _ l,k⟩

theorem replay (small : B.n ≤ A.n+2) (ok : Play s xs)
    (miss : ∀ x ∈ xs, ¬ Match ![A,A,B] x) (fit : s+3*A.n+3 ≤ t) :
    ∃ ys, Play t ys ∧ ys.length = xs.length ∧ ∀ u ∈ ys, ∃ x ∈ xs, Image A B x u := by
  exact replayWith ok miss (by omega)

/-- A long preliminary play above the repeated minimum rules out every
opening that embeds in the proposed triple. -/
theorem exclude (ha : 3 ≤ A.n) (small : B.n ≤ A.n+2)
    (warm : Play t ws) (allowed : ∀ y ∈ ws, Three y) (long : 3*A.n+4 ≤ ws.length)
    (test : ∀ y ∈ ws, High A y ∧ Two A y) (opt : Opt t Three (x::xs)) :
    ¬ Match x ![A,A,B] := by
  intro e
  have tail := opt.1.2.2
  have avoid : ∀ y ∈ xs, ¬ Match ![A,A,B] y :=
    fun y m f => opt.1.2.1 y m (TrioNext.law.trans e f)
  obtain ⟨ys,ok,len,all⟩ := replay (t:=t+ws.length) small tail avoid (by omega)
  have join : Play t (ws++ys) := by
    apply DecimalExchange.join warm ok
    intro y m u l
    obtain ⟨z,_,h⟩ := all u l
    exact h.avoid (test y m).1 (test y m).2
  have permit : ∀ u ∈ ys, Three u := by
    intro u l
    obtain ⟨z,m,h⟩ := all u l
    exact h.allowed ha (opt.2.1 _ (List.mem_cons_of_mem _ m))
  have cap := opt.2.2 _ join (List.forall_mem_append.mpr ⟨allowed,permit⟩)
  rw [List.length_append,List.length_cons,len] at cap
  omega

/-- A full-sized repeated-minimum triple cannot enter an optimal
opening. The size equality gives the reverse comparison. -/
theorem excludeFull (ha : 3 ≤ A.n) (size : B.n = A.n+2) (start : t = 3*A.n+2)
    (warm : Play t ws) (allowed : ∀ y ∈ ws, Three y) (long : 3*A.n+4 ≤ ws.length)
    (test : ∀ y ∈ ws, High A y ∧ Two A y) (opt : Opt t Three (x::xs)) :
    ¬ Match ![A,A,B] x := by
  intro h
  apply exclude ha size.le warm allowed long test opt
  exact TagTail.reverseMatch h (le_antisymm (TrioNext.mono h) (by
    change cost x ≤ A.n+A.n+B.n
    have := opt.1.1
    omega))

/-- When every arm contains A, the spare vertices necessarily go to
different arms. The allowance itself forces the exact two sizes. -/
theorem split (ha : 3 ≤ A.n) (start : t = 3*A.n+2)
    (warm : Play t ws) (allowed : ∀ y ∈ ws, Three y) (long : 3*A.n+4 ≤ ws.length)
    (test : ∀ y ∈ ws, High A y ∧ Two A y) (opt : Opt t Three (x::xs))
    (above : High A x) :
    ∃ I J, (E A I ∧ I.n = A.n+1) ∧ (E A J ∧ J.n = A.n+1) ∧
      Match x ![A,I,J] ∧ Match ![A,I,J] x := by
  have cap := opt.1.1
  obtain ⟨k,hk⟩ : ∃ k, (x k).n ≤ A.n := by
    by_contra! l
    have := l 0
    have := l 1
    have := l 2
    unfold cost at cap
    omega
  let p := Equiv.swap (0 : Fin 3) k
  let y : Trio := x ∘ p
  have l : Match y x := ⟨p,p.injective,fun _ => ProfileTrees.law.refl _⟩
  have r : Match x y :=
    ⟨p.symm,p.symm.injective,fun i => by simpa [y] using ProfileTrees.law.refl (x i)⟩
  have high := above.map r
  have h0 : (y 0).n = A.n :=
    le_antisymm (by simpa [y,p] using hk) (ProfileTrees.mono (high _))
  have a0 := TrioNext.reverse (high 0) h0.symm
  have bound : (y 0).n + (y 1).n + (y 2).n ≤ 3*A.n+2 :=
    (TrioNext.mono l).trans (cap.trans start.le)
  have l1 := ProfileTrees.mono (high 1)
  have l2 := ProfileTrees.mono (high 2)
  have n1 : A.n < (y 1).n := by
    by_contra! small
    apply exclude ha (B:=y 2) (by omega) warm allowed long test opt
    apply TrioNext.law.trans r
    refine ⟨id,Function.injective_id,?_⟩
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact a0
    · exact TrioNext.reverse (high 1) (le_antisymm l1 small)
    exact ProfileTrees.law.refl _
  have n2 : A.n < (y 2).n := by
    by_contra! small
    apply exclude ha (B:=y 1) (by omega) warm allowed long test opt
    apply TrioNext.law.trans r
    refine ⟨![0,2,1],by decide,?_⟩
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact a0
    · exact ProfileTrees.law.refl _
    exact TrioNext.reverse (high 2) (le_antisymm l2 small)
  have m : Match ![A,y 1,y 2] x := by
    apply TrioNext.law.trans _ l
    refine ⟨id,Function.injective_id,?_⟩
    intro i
    rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
    · exact high 0
    · exact ProfileTrees.law.refl _
    exact ProfileTrees.law.refl _
  refine ⟨y 1,y 2,⟨high 1,by omega⟩,⟨high 2,by omega⟩,?_,m⟩
  apply TagTail.reverseMatch m
  apply le_antisymm (TrioNext.mono m)
  change cost x ≤ A.n+(y 1).n+(y 2).n
  omega

#print axioms split
#print axioms packSize
#print axioms unpack
#print axioms send
#print axioms High.map
#print axioms Two.map
#print axioms choose
#print axioms Image.reflect
#print axioms Image.avoid
#print axioms Image.price
#print axioms Image.costBound
#print axioms Image.allowed
#print axioms replayWith
#print axioms replay
#print axioms exclude
#print axioms excludeFull
end TreeThree.StarSpare
end
